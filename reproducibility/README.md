# Reproduction / Reproducción

Lean and Mathlib revisions are pinned by the toolchain and Lake files. From the project root, build the manuscript modules and run the finite checks:

~~~sh
lake build RobustNorinSunArithmetic RobustNorinSunDensity
lake build RobustNorinSunFormalization
python verificar_norin_robusto.py
python optimizacion/verify_open_wedges.py
~~~

For the separate result on Question 8, run `lake env python question8/verify.py`. See [offline replay and the upstream revision](../question8/README.md).

To regenerate all eight PDFs from the Markdown sources using the delivered TeX template, run `python reproducibility/typeset.py /path/to/lualatex /path/to/build-directory`. This generates the TeX, runs LuaLaTeX twice, and binds each PDF to its TeX by SHA-256. Use a build directory outside this repository. Before treating a rebuild as a release, repeat the render checks and regenerate the manifest.

La auditoría completa en Lean se puede reproducir con `python reproducibility/audit_lean.py BUILD ALON_SOURCE MATHLIB_PACKAGES`. Use un directorio de compilación separado, el archivo original fijado de Alon y el directorio de paquetes de Lake con el caché de Mathlib instalado. El script comprueba el objeto Git de la fuente de Alon, compila los módulos enumerados, comprueba los axiomas y genera los dos registros de Lean.
