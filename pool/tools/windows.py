"""The research's timing test (crypto-notes 000012, code/systems/hash-node-design/windows.py) with the constants of core/src/params.rs.

It walks over every tip of one period and counts the cases that fail. shieldd makes first releases only: no fee bumps, no renewals.
"""
E, G, STEP, WINDOW, RING, REMAIN, SLOTS = 1024, 64, 16, 32, 256, 16, 190
TIPS = range(64000, 64000 + 4 * E)

def anchor(tip): return tip                                  # grid 1, lag 1: the newest block
def expiry(h): return (h + G + 1) // STEP * STEP - 1         # Rules::default_x
def admitted(h, x, tip): return x - G < tip + 1 <= x and x == expiry(h) and h <= tip and x - tip >= REMAIN

left = [expiry(anchor(t)) - t for t in TIPS]
print("blocks left when a payment is proved:", min(left), "to", max(left))
for late in (0, 8, 16, 32, 33):
    print(f"payments refused by the relay when {late} blocks pass during proving:", sum(not admitted(anchor(t), expiry(anchor(t)), t + late) for t in TIPS), "of", len(TIPS))
# a payment proved at h is merged under any anchor from h on, at most RING blocks later
print("payments that some block before their expiry could not lift:", sum(expiry(anchor(t)) - t > RING for t in TIPS))
# the oldest anchor of a block against the expiry of its payments, in blocks and in epochs
span = max(x - (t - WINDOW) for t in TIPS for x in [t + G - 1])
print("longest way from a block proof's anchor to a payment's expiry:", span, "blocks; must be below E/4 =", E // 4, span < E // 4)
print("epochs between them:", sorted({(t + G - 1) // E - (t - WINDOW + 1) // E for t in TIPS} | {(t) // E - (t - WINDOW + 1) // E for t in TIPS}), "(the circuits take 0 or 1)")
# at every block and expiry, the last closed epoch in the oldest anchor covers all epochs before the two that nullifier sets cover
bad = 0
for t in TIPS:
    for x in range(t, t + G):
        if (x + 1) % STEP: continue
        e = x // E
        for h in (t - 1, t - 1 - WINDOW):
            closed = max(j for j in range(e + 1) if h >= (j + 1) * E - 1 + E // 4)   # closed at a quarter of the next epoch
            bad += closed < e - 2
print("cases where an epoch that the nullifier sets have forgotten is not in the anchor's chain of epochs:", bad)
print("slot numbers stay in range:", min(t - ((t + G - 1) // E * E - 1) + SLOTS for t in TIPS) > 0, max(t - (t // E * E - 1) + SLOTS for t in TIPS) < 8192)
