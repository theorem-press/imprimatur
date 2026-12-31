- **Fixed: reading back long formulas had become slow.** Since space is no
  token (#43), an application is two parts side by side, and the parser tried
  every place where the first could end: `examples/uktax` took 20 s to build,
  where it had taken 4. It now tries only the places where the brackets
  opened are closed again, which loses no reading (proved), and the example
  takes about as long as before.
