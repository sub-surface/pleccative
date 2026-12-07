import { defineConfig } from 'astro/config';

export default defineConfig({
  site: 'https://pleccative.subsurfaces.net',
  // old addresses: the pages on the plane moved to the planar corner, the library became the paper page
  redirects: {
    '/arms': '/',
    '/library': '/paper',
    '/calculator': '/play',
    '/turns': '/play',
    '/debate': '/planar/debate',
    '/primes': '/planar/primes',
    '/race': '/planar/race',
    '/mandelbrot': '/planar/mandelbrot',
    '/homes': '/planar/homes',
    '/gallery': '/planar/gallery',
  },
});
