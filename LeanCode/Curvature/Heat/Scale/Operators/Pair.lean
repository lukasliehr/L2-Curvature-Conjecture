import Curvature.Heat.Scale.Operators.Dilation

/-!
# Linear maps defined on algebraic sums

Lemma `sc:sharp:interpolation` (b). The map is defined exactly on
the algebraic sum and is evaluated at the endpoints by corestriction.
The conclusions include zero endpoint bounds and infinite input cost.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation.Pair

variable {𝕜 Z E F W G H : Type*} [RCLike 𝕜]
    [AddCommGroup Z] [Module 𝕜 Z] [AddCommGroup W] [Module 𝕜 W]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {P : Pair 𝕜 Z E F} {Q : Pair 𝕜 W G H}
    {x : Z} {y : W} {a b d r t s : ℝ}

def atLeft (P : Pair 𝕜 Z E F) : E →ₗ[𝕜] P.total :=
  P.left.codRestrict P.total fun u => P.mem_total.mpr ⟨u,0,by simp⟩

def atRight (P : Pair 𝕜 Z E F) : F →ₗ[𝕜] P.total :=
  P.right.codRestrict P.total fun v => P.mem_total.mpr ⟨0,v,by simp⟩

@[simp] theorem atLeft_val (u : E) : (P.atLeft u).val = P.left u := rfl
@[simp] theorem atRight_val (v : F) : (P.atRight v).val = P.right v := rfl

variable (P Q) (A : P.total →ₗ[𝕜] Q.total)
    (hL : ∀ u, ∃ v, Q.left v = (A (P.atLeft u)).val ∧ ‖v‖ ≤ a * ‖u‖)
    (hR : ∀ u, ∃ v, Q.right v = (A (P.atRight u)).val ∧ ‖v‖ ≤ b * ‖u‖)

include hL hR

theorem transfers_map (x : P.total) : Transfers P Q a b x.val (A x).val := by
  intro u v he
  obtain ⟨u',hu,hu'⟩ := hL u
  obtain ⟨v',hv,hv'⟩ := hR v
  refine ⟨u',v',?_,hu',hv'⟩
  have h : P.atLeft u + P.atRight v = x := Subtype.ext he
  rw [hu,hv,← h,map_add]
  rfl

omit hL hR in
theorem interpolation_map (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hL : ∀ u, ∃ v, Q.left v = (A (P.atLeft u)).val ∧ ‖v‖ ≤ a * ‖u‖)
    (hR : ∀ u, ∃ v, Q.right v = (A (P.atRight u)).val ∧ ‖v‖ ≤ b * ‖u‖)
    (s : ℝ) (x : P.total) :
    (∀ r : ℝ, 0 < r → Q.K r (A x).val ≤ max a b * P.K r x.val) ∧
    Q.size s (A x).val ≤ ENNReal.ofReal (max a b) * P.size s x.val := by
  have h := transfers_map P Q A hL hR x
  exact ⟨fun _ hr => h.K_max x.property ha hr,h.size_max x.property ha s⟩

theorem interpolation_power (ha : 0 < a) (hb : 0 < b) (s : ℝ) (x : P.total) :
    Q.size s (A x).val ≤ ENNReal.ofReal (a^(1-s)*b^s) * P.size s x.val :=
  (transfers_map P Q A hL hR x).size_power x.property ha hb s

end Curvature.Interpolation.Pair
