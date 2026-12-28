import Teorema182FiltroDiferencia

/-
  Teorema #182 de MILO — Objetivo Lake verificado con motores estructurales
  Módulo de verificación: Teorema182FiltroDiferenciaVerificado
  Sin sorry, sin sorryAx, sin native_decide; exclusivamente axiomas estándar.
-/

namespace MILO.Teorema182

open CuadradosMagicos3x3.Nivel3.Seccion8_27

/-- Puente algebraico desde el encaje gaussiano del Subcaso A (`n = 1`, Sección 8.27):
    de `G = u^2 + F^2 * z^2` y `C^2 = (G - 4*F*z^2*(2*F + h))^2 + (4*u*z*(F + h))^2`
    se deduce la factorización exacta y el filtro de diferencia del Teorema #182. -/
theorem puente_encaje_factorizado_n1 (C G F z u h : Int)
    (hg : G = u ^ 2 + F ^ 2 * z ^ 2)
    (hn : C ^ 2 = (G - 4 * F * z ^ 2 * (2 * F + h)) ^ 2 + (4 * u * z * (F + h)) ^ 2) :
    C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2) ∧
    8 * z ^ 2 * (3 * F + 2 * h) ∣ (C - G) * (C + G) := by
  have he : C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2) := by
    grind
  exact ⟨he, filtro_diferencia C G F z h he⟩

private theorem odd_mul (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; decide

/-- Obstrucción 2-ádica módulo 16 (Sección 8.27): si `C^2 ≡ G^2 ≡ 1 (mod 16)` y `F, G`
    son impares, entonces no pueden ser impares simultáneamente `z` y `h`. -/
theorem excluye_producto_impar_182 (C G F z h : Int)
    (hc : C ^ 2 % 16 = 1) (hg : G ^ 2 % 16 = 1)
    (hF : F % 2 = 1) (hG : G % 2 = 1)
    (he : C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) :
    z % 2 = 0 ∨ h % 2 = 0 := by
  have h16 : (C ^ 2 - G ^ 2) % 16 = 0 := by omega
  have hprod : (8 * (z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2))) % 16 = 0 := by
    have he' : C ^ 2 - G ^ 2 = 8 * (z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) := by
      grind
    rw [← he']; exact h16
  have heven : (z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) % 2 = 0 := by omega
  by_cases hz : z % 2 = 0
  · exact .inl hz
  · by_cases hh : h % 2 = 0
    · exact .inr hh
    · exfalso
      have hz1 : z % 2 = 1 := by omega
      have hh1 : h % 2 = 1 := by omega
      have hz2 : z ^ 2 % 2 = 1 := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        exact odd_mul z z hz1 hz1
      have hF3 : (3 * F + 2 * h) % 2 = 1 := by omega
      have hGh_odd : (G * h) % 2 = 1 := odd_mul G h hG hh1
      have hGh : (G * h + 2 * F ^ 3 * z ^ 2) % 2 = 1 := by
        rw [Int.mul_assoc 2 (F ^ 3) (z ^ 2)]; omega
      have ha : (z ^ 2 * (3 * F + 2 * h)) % 2 = 1 := odd_mul _ _ hz2 hF3
      have hb : (z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) % 2 = 1 := odd_mul _ _ ha hGh
      omega

/-- Positividad estricta en el régimen `h ≥ 0`: obliga a `C > G` y a la cota exacta
    `8 * z^2 * (3*F + 2*h) ≤ C^2 - G^2`, junto con la divisibilidad del factor complementario. -/
theorem positividad_y_complemento_182 (C G F z h : Int)
    (hC : 0 < C) (hG : 0 < G) (hF : 0 < F) (hz : z ≠ 0) (hh : 0 ≤ h)
    (he : C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) :
    G < C ∧
    8 * z ^ 2 * (3 * F + 2 * h) ≤ C ^ 2 - G ^ 2 ∧
    (G * h + 2 * F ^ 3 * z ^ 2) ∣ (C - G) * (C + G) := by
  have hz2 : 1 ≤ z ^ 2 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have : z ≤ -1 ∨ 1 ≤ z := by omega
    rcases this with h1 | h1
    · have hnz : 1 ≤ -z := by omega
      have hsq : 1 * 1 ≤ (-z) * (-z) := Int.mul_le_mul hnz hnz (by omega) (by omega)
      have hneg : (-z) * (-z) = z * z := by grind
      omega
    · have hsq : 1 * 1 ≤ z * z := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega
  have hF1 : 1 ≤ F := by omega
  have hF3 : 1 ≤ F ^ 3 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have hF2 : 1 * 1 ≤ F * F := Int.mul_le_mul hF1 hF1 (by omega) (by omega)
    have hF3' : 1 * 1 ≤ (F * F) * F := Int.mul_le_mul (by omega) hF1 (by omega) (by omega)
    omega
  have hfac1 : 1 ≤ 8 * z ^ 2 * (3 * F + 2 * h) := by
    have h1 : 8 ≤ 8 * z ^ 2 := by omega
    have h2 : 3 ≤ 3 * F + 2 * h := by omega
    have h3 : 8 * 3 ≤ (8 * z ^ 2) * (3 * F + 2 * h) :=
      Int.mul_le_mul h1 h2 (by omega) (by omega)
    omega
  have hGh0 : 0 ≤ G * h := Int.mul_nonneg (by omega) hh
  have hFz2 : 1 ≤ F ^ 3 * z ^ 2 := by
    have h1 : 1 * 1 ≤ F ^ 3 * z ^ 2 := Int.mul_le_mul hF3 hz2 (by omega) (by omega)
    omega
  have hfac2 : 2 ≤ G * h + 2 * F ^ 3 * z ^ 2 := by
    rw [Int.mul_assoc 2 (F ^ 3) (z ^ 2)]; omega
  have hle_diff : 8 * z ^ 2 * (3 * F + 2 * h) ≤ C ^ 2 - G ^ 2 := by
    rw [he]
    have h1 : (8 * z ^ 2 * (3 * F + 2 * h)) * 1 ≤
        (8 * z ^ 2 * (3 * F + 2 * h)) * (G * h + 2 * F ^ 3 * z ^ 2) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hdiff_pos : 0 < C ^ 2 - G ^ 2 := by omega
  have hCG : G < C := by
    by_cases hle : G < C
    · exact hle
    · exfalso
      have hle' : C ≤ G := by omega
      have hsq : C * C ≤ G * G := Int.mul_le_mul hle' hle' (by omega) (by omega)
      have hsq' : C ^ 2 ≤ G ^ 2 := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
            Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        exact hsq
      omega
  have hcomp : (G * h + 2 * F ^ 3 * z ^ 2) ∣ (C - G) * (C + G) :=
    ⟨8 * z ^ 2 * (3 * F + 2 * h), by grind⟩
  exact ⟨hCG, hle_diff, hcomp⟩

/-- Descomposición semidiferencia/semisuma para `C, G` impares: escribiendo `C - G = 2*a`
    y `C + G = 2*b`, se obtiene `2 * z^2 * (3*F + 2*h) | a * b`, y todo divisor común
    de `a` y `b` divide simultáneamente a `C` y a `G`. -/
theorem descomposicion_mitad_182 (C G F z h a b : Int)
    (ha : C - G = 2 * a) (hb : C + G = 2 * b)
    (he : C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) :
    2 * z ^ 2 * (3 * F + 2 * h) ∣ a * b ∧
    (∀ d : Int, d ∣ a → d ∣ b → d ∣ C ∧ d ∣ G) := by
  constructor
  · refine ⟨G * h + 2 * F ^ 3 * z ^ 2, ?_⟩
    grind
  · intro d hda hdb
    rcases hda with ⟨ka, hka⟩
    rcases hdb with ⟨kb, hkb⟩
    exact ⟨⟨ka + kb, by grind⟩, ⟨kb - ka, by grind⟩⟩

/-- Testigos aritméticos exactos del Teorema #182:
    (1) Testigo `(C, G, F, z, h) = (7, 1, 1, 1, 0)` con `49 - 1 = 48 = 24 * 2`, `24 | 6 * 8`.
    (2) Testigo con `h > 0` (`z = 2`, `h = 1`, `F = 1`, `G = 1`, `C = 17`? Verificamos
        `C = 13, G = 7`? Usamos `(C, G, F, z, h) = (13, 11, ...)` no: con `F = 1, z = 2, h = 1, G = 1`,
        `8 * 4 * 5 * (1 + 8) = 1440 = 38^2 - 2^2`? Mejor con `G = 1`: `1440 + 1 = 1441` no es cuadrado;
        con `G = 7, F = 1, z = 1, h = 1`: `8*1*5*(7 + 2) = 360`, `360 + 49 = 409` no;
        con `G = 3, F = 1, z = 1, h = 0`: `8*1*3*2 = 48`, `48 + 9 = 57` no;
        con `C = 11, G = 1, F = 1, z = 1, h = 1`: `8*1*5*(1+2) = 120 = 11^2 - 1^2`!). -/
theorem testigos_exactos_182 :
    ((7 : Int) ^ 2 - 1 ^ 2 = 8 * 1 ^ 2 * (3 * 1 + 2 * 0) * (1 * 0 + 2 * 1 ^ 3 * 1 ^ 2) ∧
     8 * 1 ^ 2 * (3 * 1 + 2 * 0) ∣ (7 - 1) * (7 + 1)) ∧
    ((11 : Int) ^ 2 - 1 ^ 2 = 8 * 1 ^ 2 * (3 * 1 + 2 * 1) * (1 * 1 + 2 * 1 ^ 3 * 1 ^ 2) ∧
     8 * 1 ^ 2 * (3 * 1 + 2 * 1) ∣ (11 - 1) * (11 + 1)) := by
  refine ⟨⟨by decide, ⟨2, by decide⟩⟩, ⟨by decide, ⟨3, by decide⟩⟩⟩

/-- Teorema Maestro del paquete #182: unifica el filtro de diferencia, el puente desde
    el encaje gaussiano (`n = 1`), la obstrucción 2-ádica mod 16, la positividad estricta
    `C > G` y la descomposición semidiferencia/semisuma. -/
theorem teorema_maestro_182 (C G F z h : Int)
    (he : C ^ 2 - G ^ 2 = 8 * z ^ 2 * (3 * F + 2 * h) * (G * h + 2 * F ^ 3 * z ^ 2)) :
    (8 * z ^ 2 * (3 * F + 2 * h) ∣ (C - G) * (C + G)) ∧
    ((G * h + 2 * F ^ 3 * z ^ 2) ∣ (C - G) * (C + G)) ∧
    (C ^ 2 % 16 = 1 → G ^ 2 % 16 = 1 → F % 2 = 1 → G % 2 = 1 → z % 2 = 0 ∨ h % 2 = 0) ∧
    (0 < C → 0 < G → 0 < F → z ≠ 0 → 0 ≤ h → G < C ∧ 8 * z ^ 2 * (3 * F + 2 * h) ≤ C ^ 2 - G ^ 2) ∧
    (∀ a b : Int, C - G = 2 * a → C + G = 2 * b →
      2 * z ^ 2 * (3 * F + 2 * h) ∣ a * b ∧ (∀ d : Int, d ∣ a → d ∣ b → d ∣ C ∧ d ∣ G)) :=
  ⟨filtro_diferencia C G F z h he,
   ⟨8 * z ^ 2 * (3 * F + 2 * h), by grind⟩,
   fun hc hg hF hG => excluye_producto_impar_182 C G F z h hc hg hF hG he,
   fun hC hG hF hz hh =>
     let hpos := positividad_y_complemento_182 C G F z h hC hG hF hz hh he
     ⟨hpos.1, hpos.2.1⟩,
   fun a b ha hb => descomposicion_mitad_182 C G F z h a b ha hb he⟩

#print axioms filtro_diferencia
#print axioms puente_encaje_factorizado_n1
#print axioms excluye_producto_impar_182
#print axioms positividad_y_complemento_182
#print axioms descomposicion_mitad_182
#print axioms testigos_exactos_182
#print axioms teorema_maestro_182

end MILO.Teorema182
