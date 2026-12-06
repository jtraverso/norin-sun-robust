# Una desigualdad robusta de Norin–Sun para grafos con aristas marcadas

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Preprint 1.0 · diciembre de 2026

DOI [10.5281/zenodo.24883965](https://doi.org/10.5281/zenodo.24883965) · [Repositorio](https://github.com/jtraverso/norin-sun-robust)

## Resumen

Norin y Sun demostraron que el tamaño de un conjunto de aristas independiente respecto de los triángulos, más el número mínimo de aristas que hay que suprimir para que un grafo de $n$ vértices sea bipartito, es a lo sumo $n^2/4$. Extendemos esta desigualdad a conjuntos de aristas marcadas con conflictos. Dos marcas entran en conflicto cuando pertenecen a un mismo triángulo. Para un grafo de $n$ vértices, el error es a lo sumo $Cnt$ cuando cada marca tiene a lo sumo $t$ conflictos, y a lo sumo $2\sqrt{CnQ}$ cuando hay $Q$ pares en conflicto, donde $C=(13+\sqrt{133})/32$. Los ejemplos muestran que ambos órdenes de error son necesarios. Mediante un argumento de umbral, aplicamos la cota al empaquetamiento fraccionario de triángulos con un tope por triángulo. La desigualdad resultante admite un refinamiento que depende de la probabilidad de que la elección del umbral produzca algún conflicto. El teorema para grafos y la aplicación al empaquetamiento con tope están formalizados en Lean.

## 1. Introducción

Sea $G$ un grafo simple finito. Denotamos por $b(G)$ el número mínimo de aristas internas a las dos clases de una bipartición de sus vértices. Un conjunto de aristas es independiente respecto de los triángulos si cada triángulo contiene a lo sumo una de sus aristas. Norin y Sun demostraron que el tamaño máximo $\alpha_1(G)$ de un conjunto de este tipo satisface $\alpha_1(G)+b(G)\le n^2/4$, donde $n=|V(G)|$ [1, Teorema 4]. Nos preguntamos cuánto cambia esta cota cuando un conjunto de aristas dado presenta conflictos.

Para un conjunto de aristas marcadas $S\subseteq E(G)$, sea $\Gamma$ el grafo sobre $S$ en el que dos marcas son adyacentes si pertenecen a un mismo triángulo de $G$. Ponemos $m=|S|$, $t=\Delta(\Gamma)$ y $Q=|E(\Gamma)|$. Tomamos $t=0$ cuando $S$ es vacío. Cada par en conflicto determina un único triángulo, por lo que
$$
Q=\sum_{T\in\mathcal T(G)}\binom{|S\cap E(T)|}{2}.
$$

**Teorema 1 (Desigualdad robusta de corte).** Sea $C=(13+\sqrt{133})/32$. Entonces
$$
m+b(G)\le \frac{n^2}{4}+\min\{Cnt,\,2\sqrt{CnQ}\}. \tag{1}
$$
En particular, al maximizar sobre $S$ con $Q=0$ se recupera la desigualdad de Norin–Sun. También demostramos una versión ponderada y una desigualdad para el empaquetamiento fraccionario con tope.

La aplicación surge del trabajo del autor sobre la conjetura de Tuza para grafos split [2]. Allí, una solución fraccionaria asigna precios a las aristas del grafo y un umbral convierte esos precios en marcas. Un tope sobre los pesos individuales de los triángulos introduce holgura en el dual. Esa holgura puede permitir conflictos entre las marcas. El Teorema 1 da una forma cuantitativa de conservar esas marcas en el argumento de corte. La dualidad finita de empaquetamiento y cobertura que usamos en esta aplicación proviene del desarrollo anterior del autor en Lean sobre perfiles fraccionarios de grafos split y se incluye con su demostración [3]. El documento de formalización que acompaña al manuscrito identifica las declaraciones correspondientes de Lean y describe la verificación finita.

## 2. Demostración de la cota por grado máximo de conflicto

Sean $g_{uv}$ y $s_{uv}$ los indicadores de aristas y marcas, y sea $d_u=\sum_v s_{uv}$. Ambos indicadores se anulan en la diagonal. Para conjuntos disjuntos $X,Y$, escribimos $e(X,Y)$ y $s(X,Y)$ para los números de aristas y marcas entre ellos. Denotamos por $e(X)$ y $s(X)$ los recuentos internos correspondientes.

### 2.1. El pivote y su desigualdad local

Para una arista marcada orientada $uv$, ponemos
$$
A=N_S(u),\qquad B=N_S(v)\setminus A,\qquad U=A\cup B,\qquad Z=V(G)\setminus U.
$$
Dado un corte de $Z$, situamos $A$ y $B$ en lados opuestos e intercambiamos su posición con probabilidad $1/2$. El número esperado de aristas internas adicionales es $e(A)+e(B)+e(U,Z)/2$. Al incluir las marcas que inciden en $U$, el exceso respecto del cambio en el término cuadrático es
$$
\Phi_{uv}=e(A)+e(B)+\tfrac12e(U,Z)+s(U)+s(U,Z)
+\tfrac14|Z|^2-\tfrac14n^2. \tag{2}
$$
La siguiente desigualdad se aplica cuando ningún triángulo tiene tres marcas. La figura muestra las dos posibilidades para un par de marcas con un vértice común.

![Cuñas marcadas abierta y cerrada. Las aristas gruesas son marcas. La línea discontinua indica un par no adyacente.](marked-wedges-es.svg)

Definimos
$$
\begin{aligned}
L&=4\sum_{u,v}s_{uv}\Phi_{uv},\\
D_1&=\sum_{u,v}s_{uv}(d_u-d_v)^2,\\
f_{uv}(w)&=s_{uw}(1-g_{vw})-s_{vw}(1-g_{uw}),\\
D_2&=\sum_{u,v}(1-s_{uv})\left(\sum_w f_{uv}(w)\right)^2,\\
P&=\sum_{u,v,w}s_{uv}s_{uw}g_{vw}(d_u+d_v+d_w).
\end{aligned}
$$
Entonces
$$
L+D_1+2D_2\le 4P. \tag{3}
$$

Verificamos (3) mediante una comprobación finita de casos. Para las cuatro posiciones $u,v,w,x$, usamos $A,B,U,Z$ determinados por $u,v$ y escribimos $[E]$ para el indicador de la condición $E$. La contribución al lado izquierdo es
$$
\begin{aligned}
s_{uv}\big(&2g_{wx}([w,x\in A]+[w,x\in B])
 +(2g_{wx}+4s_{wx})[w\in U,x\in Z]\\
 &+2s_{wx}[w,x\in U]+[w,x\in Z]-1\\
 &+(s_{uw}-s_{vw})(s_{ux}-s_{vx})\big)
 +2(1-s_{uv})f_{uv}(w)f_{uv}(x).
\end{aligned}
$$
Las aristas y marcas internas aparecen dos veces en el par ordenado $w,x$, lo que explica los factores de dos. El término $[w,x\in Z]-1$ suma $|Z|^2-n^2$. Los dos últimos productos desarrollan los cuadrados. La contribución a $4P$ es
$$
4s_{uv}s_{uw}g_{vw}(s_{ux}+s_{vx}+s_{wx}).
$$
Agrupamos las cuádruplas por su soporte, el conjunto de vértices distintos que ocupan las cuatro posiciones. Para cada soporte de tamaño $k$, clasificamos los pares no ordenados en tres estados: no adyacentes, aristas ordinarias o marcas. Sumamos ambas expresiones sobre todas las aplicaciones sobreyectivas de las cuatro posiciones al soporte. La comprobación finita compara estas sumas para cada asignación sin triángulos con tres marcas. La comparación incluye así las posiciones repetidas y usa que la diagonal es nula.

| Tamaño del soporte $k$ | Asignaciones de estados antes del filtrado | Aplicaciones sobreyectivas a un soporte fijo |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 3 | 14 |
| 3 | 27 | 36 |
| 4 | 729 | 24 |

Tras el filtrado quedan 666 asignaciones entre los cuatro tamaños de soporte. El siguiente bucle las verifica. En Lean, la suma de las desigualdades verificadas sobre los soportes da (3) para grafos finitos arbitrarios.

~~~text
para k = 1, 2, 3, 4:
    para cada asignación de estados a los pares no ordenados de {0, ..., k-1}:
        si alguna terna tiene tres pares marcados: continuar
        total = 0
        para (u, v, w, x) con soporte {0, ..., k-1}:
            total += contribución derecha - contribución izquierda
        verificar total >= 0
~~~

### 2.2. Recuento de conflictos y una cota por grados

Ponemos $D=\sum_u d_u^2=\sum_{\{u,v\}\in S}(d_u+d_v)$. Para una arista marcada $uv$, ordenamos sus extremos de modo que $d_v\ge d_u$. Sean $a$ y $b$ los números de conflictos de esa arista en $u$ y $v$, respectivamente. Escribimos $s=d_u+d_v$ y $\delta=d_v-d_u$. Entonces $a+b\le t$. Un conflicto entre $uv$ y $uw$ aporta $2(d_u+d_v+d_w)$ a $P$, por los dos órdenes de los vecinos marcados de $u$. Asignamos $3s/2+\delta/2=d_u+2d_v$ a la contribución de $uv$ y $d_u+2d_w$ a la de $uw$. Su suma es $2(d_u+d_v+d_w)$. Si el conflicto está centrado en el extremo de mayor grado, se invierte el signo de $\delta/2$. El término $D_1/4$ carga $\delta^2/2$ por arista marcada. Por consiguiente,
$$
\begin{aligned}
P-D_1/4
&=\sum_{\{u,v\}\in S}
\left(\tfrac32(a+b)s+\tfrac12((a-b)\delta-\delta^2)\right)\\
&\le \tfrac32tD+\tfrac18t^2m.
\end{aligned}
\tag{4}
$$
El último paso usa $(a-b)\delta-\delta^2=(a-b)^2/4-(\delta-(a-b)/2)^2$.

Sean $M=\binom n2-e(G)$, $\mu=2m/n$ y $V=\sum_u(d_u-\mu)^2=D-2\mu m$. Si $n>0$,
$$
D\le(t+2)m+4\mu M+4V. \tag{5}
$$
Para verlo, contamos los pares ordenados de vecinos marcados distintos de cada vértice central. Hay $D-2m$ pares de este tipo. Si sus extremos son adyacentes, la cuña es cerrada. Cada par en conflicto aporta dos órdenes y $2Q\le tm$. Si los extremos no son adyacentes y uno de ellos tiene grado a lo sumo $2\mu$, hay a lo sumo $2\mu$ vecinos marcados comunes y dos órdenes por par no adyacente. Esto da a lo sumo $4\mu M$. En las cuñas restantes, ambos extremos están en $H=\{u:d_u>2\mu\}$. Ponemos $a_u=|N_S(u)\cap H|$. Entonces
$$
a_u^2\le 2\mu a_u+(d_u-2\mu)_+d_u.
$$
Si $a_u\le2\mu$, basta el primer término. En caso contrario, $a_u(a_u-2\mu)\le d_u(d_u-2\mu)$. Al sumar y usar $\sum_u a_u=\sum_{v\in H}d_v$ obtenemos $\sum_u a_u^2\le\sum_{v\in H}d_v^2$. Para $v\in H$, la desigualdad $d_v>2\mu$ implica $d_v\le2(d_v-\mu)$. De ahí que $\sum_{v\in H}d_v^2\le4V$, lo que demuestra (5).

### 2.3. Inducción y elección de la constante

Fijamos $t$ y procedemos por inducción sobre $n$ para grafos con grado de conflicto a lo sumo $t$. El grafo vacío da el caso base. Un corte aleatorio uniforme tiene costo interno esperado $e(G)/2$. Como $e(G)=n(n-1)/2-M$, esto prueba la cota buscada siempre que
$$
m\le Cnt+n/4+M/2. \tag{6}
$$

Supongamos primero que hay un triángulo con tres marcas. Quitamos sus vértices y aplicamos la hipótesis de inducción. Los tres vértices aportan una arista interna y tres marcas. Elegimos de manera independiente si intercambiamos los lados de una distribución fija $1+2$ de los vértices del triángulo. Para un vértice exterior con $j$ vecinos en el triángulo, de los cuales $h$ inciden en él mediante aristas marcadas, el costo esperado es $j/2+h$. Para todo $0\le h\le j\le3$,
$$
j/2+h\le 3/2+3h(j-1)/4.
$$
Para $j=0,1,2,3$, la diferencia entre los dos miembros, derecho menos izquierdo, es $3/2,\ 1-h,\ 1/2-h/4,\ h/2$, respectivamente. Cada arista marcada entre el vértice exterior y el triángulo genera $j-1$ conflictos con las tres marcas internas. Cada marca interna ya tiene dos conflictos dentro del triángulo. Por tanto, la suma de $h(j-1)$ sobre los vértices exteriores es a lo sumo $3(t-2)$. Reincorporar el triángulo cuesta a lo sumo $4+3(n-3)/2+9(t-2)/4$. Al restar $n^2/4-(n-3)^2/4$ queda $9t/4-11/4$, que es a lo sumo $3Ct$ porque $C>3/4$.

Supongamos ahora que ningún triángulo tiene tres marcas y que (6) falla. Entonces $m>0$. Multiplicamos la desigualdad estricta opuesta a (6) por $8\mu$ y obtenemos
$$
8\mu m>(16Ct+4)m+4\mu M.
$$
Al sustituir $V=D-2\mu m$ en (5) y usar esta desigualdad obtenemos $((16C-1)t+2)m\le3D$. Como
$$
(16C-12)(16C-1)=3,
$$
se sigue que
$$
\frac32tD+\frac18t^2m
\le\left(\frac32+\frac{3}{8(16C-1)}\right)tD=2CtD.
$$
Por (4), esto acota $P-D_1/4$. De (3) y $D_2\ge0$ se deduce $\sum_{u,v}s_{uv}\Phi_{uv}\le2CtD$. Para una arista marcada $uv$, los dos vecindarios marcados son disjuntos. Un vecino marcado común formaría un triángulo con tres marcas. Así, $\sum_{u,v}s_{uv}|U|=2D$. Existe una arista marcada orientada con $\Phi_{uv}\le Ct|U|$. Aplicamos la hipótesis de inducción a $Z$ y extendemos el corte como en (2). Una de las dos orientaciones tiene costo a lo sumo el esperado. El costo total, incluidas todas las marcas, es a lo sumo $n^2/4+Ct|Z|+\Phi_{uv}\le n^2/4+Cnt$. Esto completa la inducción.

## 3. Número total de conflictos y pesos en los vértices

Para un entero $j\ge1$, retiramos de una en una las marcas de grado de conflicto al menos $j$, calculando los grados en el conjunto de marcas que queda en cada paso. Cada retiro elimina al menos $j$ conflictos restantes, de modo que se realizan a lo sumo $Q/j$ retiros. El grafo y su costo de corte se mantienen. Las marcas restantes tienen grado de conflicto a lo sumo $j-1$. Por tanto,
$$
m+b(G)\le n^2/4+Cn(j-1)+Q/j. \tag{7}
$$
Para un real $a>0$, también podemos retirar marcas mientras el grado actual exceda $a$. El costo es a lo sumo $Q/a$ y el grado de conflicto restante es a lo sumo $a$. Para $Q>0$, minimizamos $Cna+Q/a$ en $a=\sqrt{Q/(Cn)}$. Para $Q=0$, aplicamos la cota por grado máximo de conflicto con $t=0$. Juntas, ambas observaciones demuestran (1).

**Teorema 2 (Desigualdad ponderada de corte).** Asignamos a cada vértice $u$ un peso real no negativo $w_u$. Sea $W=\sum_u w_u$, asignamos a cada arista $uv$ el peso $w_uw_v$ y denotamos por $m_w,b_w$ el peso de las marcas y el peso interno mínimo resultantes. Para una arista marcada $uv$ con pesos positivos en ambos extremos, su grado de conflicto ponderado es
$$
\sum_x w_x(s_{ux}g_{vx}+s_{vx}g_{ux}).
$$
Sea $t_w$ el máximo de estos grados, con valor cero cuando el conjunto es vacío, y pongamos $Q_w=\sum_T(\prod_{u\in T}w_u)\binom{|S\cap E(T)|}{2}$. Entonces
$$
m_w+b_w\le W^2/4+\min\{CWt_w,\,2\sqrt{CWQ_w}\}. \tag{8}
$$

*Demostración.* Si los pesos son racionales, escogemos un factor entero $k$ para que $kw_u$ sea entero. Sustituimos cada vértice $u$ por ese número de copias independientes. Cada arista original, marcada o no, se convierte en un grafo bipartito completo de aristas del mismo tipo. El número de vértices, el número de marcas, el grado máximo de conflicto y el total de conflictos se multiplican por $k,k^2,k,k^3$, respectivamente. El costo de corte se multiplica por $k^2$. En efecto, con las otras clases fijas, el costo es afín en el número de copias de un vértice situadas en cualquiera de los lados. Podemos trasladar toda esa clase al lado de menor costo y repetir el procedimiento para cada clase. Al aplicar (1) y dividir por $k^2$ obtenemos (8). Para pesos reales tomamos aproximaciones racionales con el mismo soporte positivo. Convergen tanto el costo de cada corte fijo como los recuentos ponderados. También convergen el mínimo sobre el conjunto finito de cortes y el máximo sobre el conjunto fijo de aristas marcadas con pesos positivos. Esto prueba (8). $\square$

## 4. Aplicación al empaquetamiento fraccionario de triángulos con tope

Para $0<\kappa\le1$, sea $\lambda_\kappa(G)$ el máximo de $\sum_T w_T$ sujeto a $0\le w_T\le\kappa$ y $\sum_{T\ni e}w_T\le1$. La dualidad finita de empaquetamiento y cobertura da el mismo valor al minimizar
$$
Z+\kappa U_0,\qquad
z_e,u_T\ge0,\quad \sum_{e\in T}z_e+u_T\ge1,\qquad
Z=\sum_e z_e,\quad U_0=\sum_T u_T,
$$
con las restricciones indicadas. Podemos imponer $z_e\le1$ por truncamiento. Para precios fijos, el menor $u_T$ es la parte positiva del déficit del triángulo. Por continuidad, el mínimo se alcanza en la caja compacta de precios. Escribimos $S_+=\sum_e(3z_e-1)_+$.

**Teorema 3 (Desigualdad de precios y corte con tope).** Para precios y holguras óptimos,
$$
b(G)\le n^2/4-e(G)+3\lambda_\kappa(G)-S_+/2+3Cn/(2\kappa). \tag{9}
$$
Para el experimento de umbral que se describe a continuación, sea $p$ la probabilidad de al menos un conflicto, $\rho=2\kappa/3$ y $j=\lfloor1/\rho\rfloor$. El último término de (9) puede sustituirse por
$$
pCn\bigl(2j-\rho j(j+1)\bigr). \tag{10}
$$

*Demostración.* Elegimos $a$ uniformemente en $(0,1/3]$. Suprimimos las aristas con $z_e>1-2a$ y marcamos las aristas con $z_e<a$. Una marca sobrevive porque $a\le1-2a$. Una arista se suprime cuando $a>(1-z_e)/2$ y se marca cuando $a>z_e$. Intersecamos cada intervalo con $(0,1/3]$ y multiplicamos su longitud por tres. La probabilidad de supresión es $3(1/3-(1-z_e)/2)_+=(3z_e-1)_+/2$. La probabilidad de marcar es $(1-3z_e)_+=1-3z_e+(3z_e-1)_+$. Si un par dado de aristas de un triángulo está marcado, sea $B$ el mayor de sus dos precios y sea $P$ el precio de la tercera arista. Si el triángulo sobrevive, el umbral está en $B<a\le(1-P)/2$. Como $P+2B\ge 1-u_T$, este intervalo tiene longitud a lo sumo $u_T/2$. Su probabilidad es a lo sumo $3u_T/2$. Al sumar sobre los tres pares obtenemos $q=\mathbb E Q\le 9U_0/2$, donde $Q$ cuenta ahora los conflictos del grafo que sobrevive.

Aplicamos (1) al grafo que sobrevive, reincorporamos las aristas suprimidas y tomamos la esperanza. El número esperado de marcas es $e(G)-3Z+S_+$ y el de aristas suprimidas es $S_+/2$. Así, para $A=Cn$,
$$
F:=b(G)-(n^2/4-e(G)+3Z-S_+/2)\le \mathbb E[2\sqrt{AQ}].
$$
Para $\rho>0$, al desarrollar $(\sqrt{A/\rho}-\sqrt{\rho Q})^2\ge0$ se obtiene $2\sqrt{AQ}\le A/\rho+\rho Q$. Para $\rho=2\kappa/3$ se cumple $\rho q\le3\kappa U_0$, lo cual prueba (9).

Para (10), usamos (7) con $j$ cuando $Q>0$ y la cota sin conflictos en el otro caso. Esto da $F\le pA(j-1)+q/j$ para cada entero $j\ge1$. Multiplicamos las desigualdades para $j$ y $j+1$ por $j$ y $j+1$, respectivamente. Tomamos su suma ponderada con pesos $(j+1)\rho-1$ y $1-j\rho$. Los pesos son no negativos porque $j\le1/\rho<j+1$. Su suma es $\rho$, el coeficiente de $q$. Los otros coeficientes se simplifican como sigue.
$$
\begin{aligned}
j((j+1)\rho-1)+(j+1)(1-j\rho)&=1,\\
j(j-1)((j+1)\rho-1)+j(j+1)(1-j\rho)&=2j-\rho j(j+1).
\end{aligned}
$$
La primera línea da el coeficiente de $F$ y la segunda el de $pA$. Entonces
$$
F\le pA[2j-\rho j(j+1)]+\rho q.
$$
Usamos de nuevo $\rho q\le3\kappa U_0$. $\square$

Para un grafo con un triángulo, los precios factibles $z_e=8/25$ con $u_T=1/25$ dan $p=1/25$. En efecto, hay conflictos exactamente cuando $8/25<a\le1/3$. Esto ilustra el término que depende de la probabilidad de conflicto para precios factibles. Las ecuaciones (9)–(10) usan precios óptimos, de modo que la función objetivo vale $\lambda_\kappa(G)$.

## 5. Ejemplos y orden del error

Las siguientes tres familias ilustran el orden de los términos de error del Teorema 1.

| Grafo y conjunto de marcas | Grado máximo de conflicto | Exceso $m+b(G)-n^2/4$ |
|---|---:|---:|
| $K_{s,s,s}$, con todas las aristas marcadas | $2s$ | $7s^2/4$ |
| $K_{s,s}$, con todas las aristas entre partes marcadas y un emparejamiento perfecto ordinario en una parte, $s$ par | $1$ | $s/2$ |
| $K_n$ para $n$ par, con marcas que forman copias disjuntas de $K_h$, $h\ge3$, $h\mid n$ | $2(h-2)$ | $n(h-2)/2$ |

En el primer ejemplo, $m=3s^2$. Podemos elegir un corte constante en cada una de las tres partes independientes trasladando cada parte íntegra al lado de menor costo. El corte deja $s^2$ aristas internas. Cada arista marcada pertenece a $s$ triángulos con otras dos marcas, de modo que $t=2s$. Al sustituir en $Cnt$ vemos que cualquier coeficiente universal de la cota lineal es al menos $7/24$.

En el segundo ejemplo, cada arista entre partes entra en conflicto con la que comparte su extremo en la parte opuesta y llega a la pareja del otro extremo. La bipartición deja internas las $s/2$ aristas añadidas del emparejamiento. A la inversa, fijando un vértice de la parte opuesta obtenemos $s/2$ triángulos disjuntos en aristas, uno por arista del emparejamiento. Todo corte deja al menos ese número de aristas internas. Aquí $m=s^2=n^2/4$ y el exceso es $n/4$ incluso con $t=1$.

En el último ejemplo, $m=n(h-1)/2$, $b(G)=\binom n2-n^2/4$ y $Q=3(n/h)\binom h3=n(h-1)(h-2)/2$. La razón entre el exceso y $\sqrt{nQ}$ es $\sqrt{(h-2)/(2(h-1))}$. Al tomar $h=k+3$ y $n=2(k+1)(k+3)$ obtenemos $Q/n^3\to0$ y la razón tiende a $1/\sqrt2$. Esto muestra que la cota en función del número total de conflictos tiene el orden correcto incluso cuando los conflictos son escasos en relación con $n^3$.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su cariño, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

Se utilizó ChatGPT/Codex, de OpenAI, para explorar y comprobar argumentos, desarrollar y verificar código en Lean y preparar el manuscrito. El autor es responsable de los argumentos, las citas, el código y la presentación. Ningún sistema de inteligencia artificial figura como autor.

## Referencias

1. Sergey Norin y Yue Ru Sun. *Triangle-independent sets vs. cuts*. 2016. [arXiv:1602.04370](https://arxiv.org/abs/1602.04370).
2. Juan Pablo Traverso Gianini. *Proyecto de formalización de Tuza y Norin–Sun*. [Repositorio del proyecto](https://github.com/jtraverso/tuza-norin-sun-palomar).
3. Juan Pablo Traverso Gianini. *Dualidad finita de empaquetamiento y cobertura*, en la formalización de perfiles fraccionarios de grafos split. [Fuente fijada en Lean](https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean).
