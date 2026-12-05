// The game setup, once: every option with its label, its tooltip and a tooltip for each choice. The lobby
// (hackenbush.astro, at build time) and the host's room settings (hb-client.js) are both drawn from this.

export const SIZE_TIP = 'How big each arm is. One limb is grown at random, then copied round all three arms with the colours turned, so every player faces exactly the same picture.';

/** [key, label, tip, [[value, text, tip], …]] */
export const SETUP = [
  ['shape', 'Shape', 'How the branches grow. Every arm grows the same way.', [
    ['bush', 'Bushes', 'Short limbs that fork: lots of small decisions, and cuts that only take a little down.'],
    ['stalks', 'Stalks', 'Long chains with few forks: a cut low down takes a lot with it.'],
  ]],
  ['mix', 'Colours', 'How often the colour changes as you climb a branch. All three players get the same mix.', [
    ['calm', 'Calm', 'Colours run on for a while: longer runs of your own edges, so it plays more like a counting race.'],
    ['mixed', 'Mixed', 'About half the joints change colour.'],
    ['tangled', 'Tangled', 'The colour changes at every joint: every edge holds up someone else’s, so most cuts decide another player’s fate. The default: it leaves the first mover doomed least often.'],
  ]],
  ['neutral', 'Grey', 'Grey edges belong to nobody, so anyone may cut them (Conway’s Hackenbush Hotchpotch). They make positions that are not numbers.', [
    ['0', 'None', 'Only red, green and blue.'],
    ['1', '1 per arm', 'Three grey edges, one in each arm.'],
    ['2', '2 per arm', 'Six grey edges: shared ground to fight over.'],
  ]],
  ['until', 'Rules', 'When the game ends, and who scores.', [
    ['last', 'Last one standing', 'Play on until one player is left: 2 points for first, 1 for second, 0 for third.'],
    ['first', 'First out loses', 'Stop when the first player is out; the other two get a point each. The films play this way.'],
  ]],
  ['clock', 'Clock', 'Minutes each, plus seconds back after every cut. Run out and you are out; your edges stay on the board, frozen.', [
    ['1+2', '1+2', 'Bullet: a minute each, two seconds back per cut.'],
    ['3+2', '3+2', 'Blitz.'],
    ['5+5', '5+5', 'Quick, with a little room to think.'],
    ['10+2', '10+2', 'Room for a proper think. The default.'],
    ['15+10', '15+10', 'Slow and thoughtful.'],
    ['none', 'none', 'No clock, so casual and unrated. Anyone gone for 90 seconds still forfeits.'],
  ]],
  ['games', 'Match', 'A match plays one position again, rotating the colours. Where you sit matters a lot (second to move does best), so three games is the fair way.', [
    ['3', '3 games', 'Everyone moves first, second and third once: the fair way, and the only rated one.'],
    ['1', '1 game · casual', 'Quicker, and unrated: the seat you are dealt matters too much to count.'],
  ]],
];

export const BOT_TIPS = {
  easy: 'Greedy or random cuts. Rated 900.',
  strong: 'Plays the solver’s best cuts. Rated 1500.',
};
