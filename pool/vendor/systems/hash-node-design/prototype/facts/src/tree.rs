//! A tree of facts as its prover knows it, to find the paths of imports.
use crate::{values::*, *}; use std::sync::Arc;

#[derive(Clone, Debug, PartialEq)]
pub enum Node { /** a fact, Z, or a subtree known by its digest */ Leaf, Sn(Tree, Tree), At(Tree, Dg) }
#[derive(Clone, Debug, PartialEq)]
pub struct Tree { pub root: Dg, pub node: Arc<Node> }
impl Tree {
    pub fn leaf(d: Dg) -> Tree { Tree { root: d, node: Arc::new(Node::Leaf) } }
    pub fn empty() -> Tree { Tree::leaf(Z) }
    pub fn sn(l: Tree, r: Tree) -> Tree { Tree { root: sn(&l.root, &r.root), node: Arc::new(Node::Sn(l, r)) } }
    pub fn at(t: Tree, anc: Dg) -> Tree { Tree { root: at(&t.root, &anc), node: Arc::new(Node::At(t, anc)) } }
    pub fn packed(v: &[Tree]) -> Tree { let mut v = v.to_vec(); while v.len() > 1 { v = v.chunks(2).map(|p| if p.len() == 2 { Tree::sn(p[0].clone(), p[1].clone()) } else { p[0].clone() }).collect(); } v.pop().unwrap() }
    /// The shortest path of sn steps from the value to the root.
    pub fn find(&self, x: &Dg) -> Option<Path> { if self.root == *x { return Some(vec![]); }
        let Node::Sn(l, r) = &*self.node else { return None };
        [(l, r, false), (r, l, true)].into_iter().filter_map(|(a, b, s)| a.find(x).map(|mut p| { p.push((s, b.root)); p })).min_by_key(|p| p.len()) }
    /// The at nodes under sn steps.
    pub fn sources(&self) -> Vec<&Tree> { match &*self.node { Node::Leaf => vec![], Node::At(..) => vec![self], Node::Sn(l, r) => [l.sources(), r.sources()].concat() } }
    pub fn halves(&self) -> Option<(&Tree, &Tree)> { if let Node::Sn(l, r) = &*self.node { Some((l, r)) } else { None } }
    pub fn depth(&self) -> usize { match &*self.node { Node::Sn(l, r) => 1 + l.depth().max(r.depth()), _ => 0 } }
}
