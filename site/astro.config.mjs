import { defineConfig } from 'astro/config';

export default defineConfig({
  site: 'https://pleccative.subsurfaces.net',
  // the old calculator pages now live in the playground
  redirects: {
    '/calculator': '/play#m=plane',
    '/turns': '/play#m=plane&p=1&e=⟨3,1,0⟩',
  },
});
