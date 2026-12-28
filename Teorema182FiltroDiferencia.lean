/-
  Teorema #182 de MILO — Extracto puro verificado en Lean 4.36.0
  Fuente en el repositorio MILO:
    FORMAL_N3/FactorizacionSubcasoA8_27.lean (líneas 27–32, Sección 8.27)
  Autor del proyecto MILO: Guillermo Antonio Rojas Avilés (Honda, Tolima, Colombia)
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_27

/-- Teorema #182 de MILO: extracción del factor completo `8 * z^2 * (3 * F + 2 * h)`
    como divisor de `(C - G) * (C + G)` en el Subcaso A de Nivel 3 (`c = 2`),
    incluso si `3 * F + 2 * h` comparte factores primos con `z`. -/
theorem filtro_diferencia (C G F z h : Int)
    (he : C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) :
    8 * z ^ 2 * (3 * F + 2 * h) ∣ (C - G) * (C + G) := by
  exact ⟨G * h + 2 * F ^ 3 * z ^ 2, by grind⟩

#print axioms filtro_diferencia

end CuadradosMagicos3x3.Nivel3.Seccion8_27
