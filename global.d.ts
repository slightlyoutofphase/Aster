interface ImportMeta {
  readonly dirname: string;
}

declare module "*.css" {
  const stylesheet: string;
  export default stylesheet;
}
