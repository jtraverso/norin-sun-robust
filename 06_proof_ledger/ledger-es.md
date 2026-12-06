# Registro de la demostración de la desigualdad robusta de Norin–Sun

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · diciembre de 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repositorio](https://github.com/jtraverso/norin-sun-robust)

## 1. Cota de corte e inducción

El [manuscrito](../01_manuscript/norin-sun-es.md) toma $C=(13+\sqrt{133})/32$ y demuestra
$$
m+b(G)\le n^2/4+\min\{Cnt,\,2\sqrt{CnQ}\}.
$$

| Paso | Comprobación |
|---|---|
| Pivote y desigualdad local (2)–(3) | Agrupar las cuádruplas ordenadas por su soporte. El certificado finito incluye los vértices repetidos. [FourPositionGlobal.lean](../formalizacion/FourPositionGlobal.lean) |
| Recuento de conflictos (4)–(5) | Cargar cada par en conflicto a sus dos marcas y conservar el cuadrado de las diferencias de grado. Contar las cuñas abiertas por pares no adyacentes y grados marcados altos. [PivotIncidence.lean](../formalizacion/PivotIncidence.lean) · [ColoredBudget.lean](../formalizacion/ColoredBudget.lean) |
| Reincorporación en la inducción | Fijar la cota de conflicto. Usar el corte uniforme, un triángulo con tres marcas o un pivote. El cálculo escalar usa $(16C-12)(16C-1)=3$. [RobustNorinSunLinear.lean](../formalizacion/RobustNorinSunLinear.lean) |
| Número total de conflictos | Retirar marcas de grado de conflicto restante alto y minimizar la cota resultante. [RobustNorinSunSqrt.lean](../formalizacion/RobustNorinSunSqrt.lean) |

## 2. Cota ponderada y empaquetamiento con tope

Para el teorema ponderado, las multiplicidades enteras sustituyen los vértices por clases independientes. El orden, el peso marcado, el grado máximo de conflicto y el número de conflictos se multiplican por $k,k^2,k,k^3$. El costo de corte se multiplica por $k^2$. La aproximación racional conserva el soporte positivo. [WeightedRobust.lean](../formalizacion/WeightedRobust.lean)

Para el teorema de empaquetamiento con tope, el programa lineal usa una fila por arista del grafo y una fila de tope por triángulo. Los números esperados de aristas suprimidas, marcas y conflictos se evalúan antes de promediar el corte. El refinamiento por probabilidad de conflicto utiliza dos umbrales enteros de poda consecutivos. [ThresholdMoments.lean](../formalizacion/ThresholdMoments.lean) · [ThresholdSupport.lean](../formalizacion/ThresholdSupport.lean) · [CappedPrimalDual.lean](../formalizacion/CappedPrimalDual.lean)

## 3. Reproducción

El [documento de formalización](../05_formalization/companion-es.md) vincula los enunciados con las declaraciones de Lean. El [registro de compilación](../audit/LEAN-BUILD.txt) contiene las comprobaciones de axiomas. La [nota sobre la Pregunta 8](../07_question8/question8-es.md) presenta por separado el argumento de los conos y la fuente de su prueba formal.

