# La Pregunta 8 y los grafos sin triángulos

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · diciembre de 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repositorio](https://github.com/jtraverso/norin-sun-robust)

## Teorema necesario

El Teorema 1.1 de Jeong Han Kim, en *The Ramsey Number $R(3,t)$ has Order of Magnitude $t^2/\log t$*, proporciona, para todo $n$ suficientemente grande, un grafo $H$ sin triángulos, con $n$ vértices y
$$
\alpha(H)\le 9\sqrt{n\log n}.
$$
Al dividir por $n$ se obtiene $\alpha(H)/n\le9\sqrt{\log n/n}\to0$. La demostración de Kim usa un proceso semialeatorio de aristas y el argumento de concentración del Lema 2.1. Para la Pregunta 8 basta una sucesión cuya razón de independencia tienda a cero. [Kim, Teorema 1.1 y Lema 2.1](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf)

## Consecuencia para la pregunta original

Sea $H^+$ el grafo que resulta de añadir un vértice universal a un grafo $H$ sin triángulos. Cada uno de sus triángulos consta de una arista base $uv$ de $H$ y las dos aristas radiales hacia $u,v$. Denotamos por $\tau_i$ el tamaño mínimo de un conjunto de aristas que contiene al menos $i$ aristas de cada triángulo.

Una cobertura mínima por vértices de $H$ da una cobertura simple de triángulos de $H^+$ al seleccionar las aristas radiales correspondientes. A la inversa, tomamos una cobertura simple cualquiera de $H^+$. Formamos un conjunto de vértices con los extremos en $H$ de las aristas radiales seleccionadas y un extremo de cada arista base seleccionada. Toda arista de $H$ incide en este conjunto de vértices, cuya cardinalidad es a lo sumo el tamaño de la cobertura de triángulos. Esto prueba $\tau_1(H^+)=n-\alpha(H)$. Las $n$ aristas radiales forman una cobertura doble. Por tanto, siempre que $\alpha(H)<n$,
$$
1\le \frac{\tau_2(H^+)}{\tau_1(H^+)}
 \le \frac{n}{n-\alpha(H)}.
$$
Para la familia anterior, el término derecho tiende a $1$. En la Pregunta 8, Norin y Sun identifican $c_\tau$ con la mayor cota inferior universal de esta razón sobre los grafos con un triángulo. La familia de conos da $c_\tau\le1$ y la desigualdad $\tau_2\ge\tau_1$ da $c_\tau\ge1$. Por tanto, el argumento escrito da $c_\tau=1$. La [prueba completa en Lean](../question8/Question8.lean) usa un resultado intermedio de Alon verificado para obtener la familia de grafos e identifica las coberturas de los conos con las coberturas usuales de triángulos por aristas. [Norin–Sun, Pregunta 8](https://arxiv.org/pdf/1602.04370#page=13)

## Una prueba finita de la cota propuesta de $5/3$

Los vértices del grafo de Clebsch son los 16 subconjuntos de cardinalidad par de un conjunto de cinco elementos. Dos vértices son adyacentes cuando su diferencia simétrica tiene cuatro elementos. La enumeración exacta da 40 aristas, ningún triángulo y número de independencia cinco. Para comprobarlo se examinan los 8.008 subconjuntos de seis vértices. El conjunto vacío junto con los cuatro subconjuntos de tamaño dos que contienen un elemento fijo da un testigo de cinco vértices. El cono tiene 17 vértices, $\tau_1=11$ y $\tau_2\le16$, por lo que $\tau_2/\tau_1\le16/11<5/3$. Esta comprobación finita refuta la cota inferior propuesta. La familia asintótica determina el coeficiente universal exacto.

## Demostración de existencia mediante muestreo y supresión

Para enteros $k\ge2$, tomamos un grafo aleatorio sobre $N=k^8$ vértices e incluimos cada arista de manera independiente con probabilidad $p=k^{-6}$. Denotamos por $T$ el número de triángulos y ponemos $s=k^7$. Entonces
$$
\mathbb E T=\binom N3 p^3\le k^6/6,\qquad
\Pr(T\ge N/2)\le 1/(3k^2).
$$
Para un conjunto fijo de tamaño $s$, la independencia exige que estén ausentes las $\binom{s}{2}$ aristas posibles entre sus vértices. Al sumar sobre los conjuntos de tamaño $s$ y usar $1-p\le e^{-p}$, obtenemos
$$
\Pr(\alpha(G)\ge s)
 \le \binom Ns(1-p)^{\binom s2}
 \le \exp\bigl(8k^7\log k-(k^8-k)/2\bigr)\longrightarrow0.
$$
El exponente tiende a $-\infty$ porque su cociente por $k^8$ tiende a $-1/2$. Para $k$ suficientemente grande, la suma de las probabilidades de ambos sucesos adversos es menor que uno. Elegimos un grafo en el que no ocurra ninguno de ellos. Retiramos un vértice de cada triángulo del grafo y tomamos el grafo inducido sobre los vértices restantes. El procedimiento suprime a lo sumo $T$ vértices, deja más de $k^8/2$ y no puede crear un conjunto independiente de tamaño $s$ que antes no existiera. Por tanto, el grafo sin triángulos resultante tiene razón de independencia menor que $2/k$.

Este argumento da otra demostración de la existencia requerida mediante una distribución producto finita, la desigualdad de Markov, la cota de la unión y la supresión de vértices. El argumento de convergencia y la reducción a conos pueden desarrollarse por separado del cálculo probabilístico finito.

## Fuente verificada de la formalización

El código Lean del teorema de Alon sobre grafos sin triángulos de diámetro dos contiene dos declaraciones intermedias pertinentes. `Erdos134.exists_Gm_bounded_indep` proporciona un supergrafo sin triángulos de número de independencia a lo sumo $5cn$ bajo hipótesis explícitas, y `Erdos134.binom_entropy_bound` satisface su estimación binomial. Partimos del grafo vacío y escogemos un real positivo fijo y pequeño $c\le1/10$. Para $n$ grande se cumplen las cotas inferiores sobre $c$ y la razón de independencia es a lo sumo $5c$. Al tomar $c$ arbitrariamente pequeño se obtiene el lema de existencia necesario. La prueba formal fija y recompila la fuente pertinente con atribución. La [guía de reproducción](../question8/README.md) registra el cambio de compatibilidad y la auditoría de axiomas. [Fuente Lean de Aristotle y Boris Alexeev](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos134.lean)

