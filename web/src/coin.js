// The coin's public details, served at /token.json with its picture at /token.png.
import { config } from './config.js';

export const coin = {
  name: config.name,
  symbol: config.token?.symbol || 'ZSOL',
  description: `${config.fullName}. A fork of Solana with post quantum private payments built in.`,
  image: `${config.siteUrl}/token.png`,
  uri: `${config.siteUrl}/token.json`,
};
export function details() {
  const links = { website: config.siteUrl, ...(config.xUrl && { twitter: config.xUrl }) };
  const { uri, ...shown } = coin;
  return { ...shown, ...links, extensions: links };
}
