// Flavour: one quote at the foot of every page, and did-you-knows on the Hackenbush page. A visitor should
// rarely see the same line twice running, so the last one shown is remembered and skipped.
// Quotes marked `attributed` are widely repeated but not securely sourced; we say so rather than pretend.

export const QUOTES = [
  { q: 'Mathematics is the art of giving the same name to different things.', who: 'Henri Poincaré' },
  { q: 'The essence of mathematics lies in its freedom.', who: 'Georg Cantor' },
  { q: 'In mathematics the art of proposing a question must be held of higher value than solving it.', who: 'Georg Cantor' },
  { q: 'God made the integers; all else is the work of man.', who: 'Leopold Kronecker', attributed: true },
  { q: 'Mathematics is the queen of the sciences, and number theory is the queen of mathematics.', who: 'Carl Friedrich Gauss' },
  { q: 'There have been only three epoch-making mathematicians: Archimedes, Newton, and Eisenstein.', who: 'Carl Friedrich Gauss', attributed: true, note: 'Eisenstein’s integers live in the planar corner.' },
  { q: 'Young man, in mathematics you don’t understand things. You just get used to them.', who: 'John von Neumann' },
  { q: 'It is impossible to be a mathematician without being a poet in soul.', who: 'Sofia Kovalevskaya' },
  { q: 'Pure mathematics is, in its way, the poetry of logical ideas.', who: 'Albert Einstein' },
  { q: 'Beauty is the first test: there is no permanent place in the world for ugly mathematics.', who: 'G. H. Hardy' },
  { q: 'We must know. We will know.', who: 'David Hilbert' },
  { q: 'The shortest path between two truths in the real domain passes through the complex domain.', who: 'Jacques Hadamard', attributed: true },
  { q: 'The moving power of mathematical invention is not reasoning but imagination.', who: 'Augustus De Morgan' },
  { q: 'A mathematician is a device for turning coffee into theorems.', who: 'Alfréd Rényi', attributed: true },
  { q: 'Do not worry about your difficulties in mathematics. I can assure you mine are still greater.', who: 'Albert Einstein' },
  { q: 'What we know is not much. What we do not know is immense.', who: 'Pierre-Simon Laplace', attributed: true },
  { q: 'Mathematics is a game played according to certain simple rules with meaningless marks on paper.', who: 'David Hilbert', attributed: true },
  { q: 'Number rules the universe.', who: 'Pythagoras', attributed: true },
];

export const HB_FACTS = [
  'John Conway built the surreal numbers out of games like Hackenbush, and wrote them up in On Numbers and Games (1976).',
  'Donald Knuth named the surreal numbers, in a 1974 novella about two students who rediscover them on a desert island.',
  'Hackenbush is one of the stars of Winning Ways for your Mathematical Plays (1982), by Berlekamp, Conway and Guy.',
  'In two-player Hackenbush every position is a number. A red stalk with a blue edge on top is worth exactly one half.',
  'Hackenbush Hotchpotch is the Winning Ways name for Hackenbush with green edges that either player may cut. Our grey edges are the three-player version.',
  'Three-player games have no tidy theory like Conway’s: a player who cannot win can still choose who does.',
  'In a position that looks the same after a third of a turn, the first player can always be forced out by the other two copying each cut round the tripod.',
  'With separated colours a position’s value is its edge counts ⟨r, g, b⟩, where one of each colour counts as nothing: a full round of play removes exactly that.',
  'The tripod’s three arms are exactly the ties: on an arm two players have the same count, and whoever moves first runs out first.',
  'A frozen edge never breaks, so it is the same as gluing its two ends together. That is why the last two still play a number.',
  'Each cut of a single edge steps the value one unit away from the mover’s arm. A full round traces a little triangle.',
  'A seed names a position forever: the generator uses the same small random number generator in every browser and on the server.',
];

/** Pick an item, avoiding the one last shown under this key. */
export function pickFresh(list, key) {
  let last = -1;
  try { last = Number(localStorage.getItem(key) ?? -1); } catch { /* private mode */ }
  let i = Math.floor(Math.random() * list.length);
  if (list.length > 1 && i === last) i = (i + 1 + Math.floor(Math.random() * (list.length - 1))) % list.length;
  try { localStorage.setItem(key, String(i)); } catch { /* private mode */ }
  return { item: list[i], index: i };
}
