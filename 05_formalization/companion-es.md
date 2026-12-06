# Documento de formalización de *Una desigualdad robusta de Norin–Sun para grafos con aristas marcadas*

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · diciembre de 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repositorio](https://github.com/jtraverso/norin-sun-robust)

Este documento identifica las declaraciones de Lean que corresponden al [manuscrito](../01_manuscript/norin-sun-es.md), describe la comprobación finita y registra las dependencias de las pruebas. El [registro de la demostración](../06_proof_ledger/ledger-es.md) vincula cada parte de la prueba con su verificación formal.

## 1. Del manuscrito a Lean

Un grafo y sus marcas se representan mediante grafos simples `G` y `S` sobre el mismo tipo finito, con $S\le G$. Un corte es una asignación booleana a los vértices. Los teoremas de Lean producen un corte que satisface la cota indicada. Minimizar su costo interno sobre todos los cortes da los enunciados del manuscrito en términos de $b(G)$.

| Manuscrito | Declaración en Lean | Fuente |
|---|---|---|
| §2.1, desigualdad de cuatro posiciones | `RobustNorinSun.FourPositions.inequalities_on_graph` | [FourPositionGlobal.lean](../formalizacion/FourPositionGlobal.lean) |
| §2.2, recuento de conflictos | `weighted_wedge_sum` y cálculo de absorción del pivote | [PivotIncidence.lean](../formalizacion/PivotIncidence.lean), [PivotAbsorption.lean](../formalizacion/PivotAbsorption.lean) |
| §2.3, constante e inducción sobre grafos | `RobustNorinSunDensity.cutConstant`, `robust_norin_sun_linear`, `RobustNorinSun.exists_cut_robust` | [RobustNorinSunDensity.lean](../optimizacion/RobustNorinSunDensity.lean), [RobustNorinSunLinear.lean](../formalizacion/RobustNorinSunLinear.lean), [RobustNorinSunGraph.lean](../formalizacion/RobustNorinSunGraph.lean) |
| Teorema 1, corte común para ambas cotas | `RobustNorinSun.exists_cut_robust_min` | [RobustNorinSunSqrt.lean](../formalizacion/RobustNorinSunSqrt.lean) |
| Ecuación (7), poda entera | `RobustNorinSun.exists_cut_integer_threshold` | [IntegerConflictCut.lean](../formalizacion/IntegerConflictCut.lean) |
| Teorema 2, cota ponderada | `RobustNorinSun.exists_cut_weighted` | [WeightedRobust.lean](../formalizacion/WeightedRobust.lean) |
| Teorema 3, existencia de óptimos e igualdad primal-dual | `RobustNorinSun.capped_primal_attains_dual`, `RobustNorinSun.capped_primal_eq_dual` | [CappedPrimalDual.lean](../formalizacion/CappedPrimalDual.lean) |
| Teorema 3, cota general y cota según la probabilidad de conflicto | `RobustNorinSun.exists_cut_capped_dual`, `RobustNorinSun.exists_cut_capped_primal_support` | [CappedDualOptimum.lean](../formalizacion/CappedDualOptimum.lean), [CappedPrimalDual.lean](../formalizacion/CappedPrimalDual.lean) |
| §4, probabilidad de conflicto bajo el umbral y ejemplo | `supportProbability_eq_measure`, `supportProbability_const_example` | [ThresholdSupport.lean](../formalizacion/ThresholdSupport.lean) |
| §5, ejemplos extremales y límite | `tripartite_constant_lower`, `matching_linear_excess`, `block_excess_attained`, `block_scale_limits` | [ExtremalTripartite.lean](../formalizacion/ExtremalTripartite.lean), [ExtremalMatching.lean](../formalizacion/ExtremalMatching.lean), [AsymptoticBlocks.lean](../formalizacion/AsymptoticBlocks.lean) |

En la inducción sobre el grafo, la cota $t$ del grado de conflicto se mantiene fija al pasar a subgrafos inducidos. Para trasladar el certificado de los grafos de orden a lo sumo cuatro a un tipo finito arbitrario, agrupamos las cuádruplas ordenadas por su soporte, reetiquetamos cada soporte y sumamos las desigualdades certificadas. La identidad entera del refinamiento por umbral se prueba antes de sustituir el valor óptimo primal.

## 2. Verificación finita

Cada uno de los $\binom k2$ pares no ordenados de un soporte de tamaño $k\le4$ puede tener tres estados. El certificado recorre las $1+1+3+27+729=761$ asignaciones, incluido el orden cero. Comprueba las cuádruplas sobreyectivas, también las que repiten vértices. La táctica ordinaria `decide` de Lean prueba las comparaciones finitas. El teorema principal para grafos usa la desigualdad trasladada a través del cálculo certificado del pivote ponderado.

El lector en Python calcula los coeficientes por inclusión-exclusión sobre los soportes inducidos. Esto ofrece una forma independiente de reconstruir las sumas. El manuscrito también especifica el bucle directo de la Sección 2.1. [Certificado en Lean](../formalizacion/FourPositionCertificate.lean) · [Traslado](../formalizacion/FourPositionTransport.lean) · [Lector en Python](../verificar_norin_robusto.py)

## 3. Dependencias y reproducción

La [versión de herramientas](../lean-toolchain) fija Lean `v4.35.0-rc3`. La [configuración de Lake](../lakefile.toml) fija Mathlib en `c55e6e786f49471c72fbddbec5415808896aec1e`. Declara las bibliotecas de componentes y el objetivo de formalización. El proyecto incluye la prueba de dualidad finita de empaquetamiento y cobertura. Esta proviene del desarrollo del autor sobre perfiles fraccionarios de grafos split, en el commit `f8690bcba57bddc5deefd8626f5b07e0d63e6086`. El empaquetamiento con tope aplica el teorema a filas indexadas por las aristas del grafo, más una fila de tope por triángulo. Las columnas corresponden a los triángulos. [Prueba incluida](../formalizacion/FiniteLPDuality.lean) · [Fuente original](https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean)

Con las dependencias fijadas disponibles, ejecute estas órdenes desde la raíz del proyecto.

~~~sh
lake build RobustNorinSunArithmetic RobustNorinSunDensity
lake build RobustNorinSunFormalization
python verificar_norin_robusto.py
python optimizacion/verify_open_wedges.py
~~~

La auditoría de la edición recompila las fuentes Lean registradas y guarda los informes de axiomas en el [registro de compilación](../audit/LEAN-BUILD.txt). Para las declaraciones que respaldan el manuscrito, la auditoría reportó únicamente `propext`, `Classical.choice` y `Quot.sound`, sin `sorryAx`. En particular, la igualdad primal-dual para el empaquetamiento con tope depende de la prueba formal de programación lineal finita. El resultado de Norin y Sun se recupera al poner $Q=0$, de modo que su teorema se cita como antecedente.

## 4. Formalización separada de la Pregunta 8

El cálculo de [ConeRatio.lean](../formalizacion/ConeRatio.lean) demuestra el límite de la razón entre las coberturas del cono a partir de una familia cuya razón de independencia tiende a cero. El Teorema 1.1 de Kim proporciona esa familia en el argumento escrito mediante $\alpha(H)\le9\sqrt{n\log n}$. Las dos declaraciones de [RamseyConeBridge.lean](../formalizacion/RamseyConeBridge.lean) verifican la implicación a partir de la cota de Kim y el paso de razones de independencia arbitrariamente pequeñas a una sucesión de conos. El [documento sobre la Pregunta 8](../07_question8/question8-es.md) deduce el coeficiente exacto $c_\tau=1$ y da una prueba de existencia más corta mediante muestreo aleatorio y supresión de vértices. La prueba formal de la [Pregunta 8](../question8/Question8.lean) da el valor exacto $c_\tau=1$. [ConeTriangleCover.lean](../formalizacion/ConeTriangleCover.lean) identifica los parámetros del cono con los números de cobertura de triángulos usuales. [SmallIndependence.lean](../question8/SmallIndependence.lean) obtiene la familia de grafos a partir de la formalización verificada de Alon. Las [instrucciones de reproducción](../question8/README.md) fijan esa fuente y dan la orden de verificación. [Kim, Teorema 1.1](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf) · [Norin y Sun, Pregunta 8](https://arxiv.org/pdf/1602.04370#page=13)
