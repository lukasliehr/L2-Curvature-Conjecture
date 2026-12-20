import Curvature.Harmonic.FirstDifference.Interpolation
import Curvature.Harmonic.FirstDifference.Polynomial
import Curvature.Harmonic.DifferenceProducts.Inverse

/-!
# The localized Ricci equation after one difference

Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`), Steps 2 and 3. On the left
the shifted Hessian is paired with the cutoff times the difference of the
inverse. On the right each difference of an inverse requires just L⁶,
and only a difference of a gradient needs the L³ estimate with growth b.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

variable {V : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {P : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} {S : Set (X 3)} {e : Fin 3} {η : Scalar} {b : ℝ → ℝ}

private theorem inverse_controlled {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : Comparable V Λ g)
    (hs : IsCompact S) (ho : S ⊆ V)
    (hA : ∀ i j, Uniform (volume.restrict S) ⊤ (fun _ x => (g x)⁻¹ i j))
    (hTA : ∀ i j, Uniform (volume.restrict S) ⊤ (fun h x => (g (x + h • axis e))⁻¹ i j))
    (hdg : ∀ i j, Controlled (volume.restrict S) p b
      (fun h x => η x * delta e h 1 (fun y => g y i j) x))
    (i j : Fin 3) : Controlled (volume.restrict S) p b
      (fun h x => η x * delta e h 1 (fun y => (g y)⁻¹ i j) x) := by
  have hh := Controlled.sum (fun a => Controlled.sum (fun c =>
    ((hdg a c).mul_left (r := p) (hA i a)).mul (r := p) (hTA c j)) hp) hp
  refine (hh.const_mul (-1)).congr ?_
  filter_upwards [eventually_shift_mem hs ho e 1] with h ht
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  have hy : x + h • axis e ∈ V := by simpa using ht x hx
  have he := diff_inverse (hg.positive x (ho hx)).det_pos.ne'
    (hg.positive _ hy).det_pos.ne' i j
  simp only [delta_succ,delta_zero,he,neg_one_mul,mul_neg]
  simp only [Finset.mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring)

private theorem principal_identity (A : X 3 → Mat 3) (K : X 3 → Fin 3 → Jet 3)
    (e : Fin 3) (h : ℝ) (i j : Fin 3) (x : X 3) :
    delta e h 1 (fun y => principal (A y) (K y) i j) x =
      (∑ a, ∑ c, A x a c * delta e h 1 (fun y => K y a c i j) x) +
      (∑ a, ∑ c, delta e h 1 (fun y => A y a c) x * K (x + h • axis e) a c i j) := by
  simp only [principal,delta_sum]
  simp only [delta_succ,delta_zero,diff_mul,Finset.sum_add_distrib]

/-- The factor b may contain the square root of the total Hessian size
from `first_interpolation`. The two sides of the weak equation use the
same representatives. Each difference equality holds a.e. for its own step. -/
theorem first_principal (hg : Comparable V Λ g)
    (heq : ∀ᵐ x ∂volume.restrict (V : Set (X 3)), ∀ i j,
      principal (g x)⁻¹ (K x) i j = 2 * Q (g x)⁻¹ (P x) i j)
    (hs : IsCompact S) (ho : S ⊆ V) (hη : Continuous η)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), 1 ≤ b h)
    (hP : ∀ i j k, Uniform (volume.restrict S) 6 (fun _ x => P x i j k))
    (hTP : ∀ i j k, Uniform (volume.restrict S) 6 (fun h x => P (x + h • axis e) i j k))
    (hTK : ∀ a c i j, Uniform (volume.restrict S) 2
      (fun h x => K (x + h • axis e) a c i j))
    (hdg : ∀ i j, Uniform (volume.restrict S) 6
      (fun h x => delta e h 1 (fun y => g y i j) x))
    (hηdg : ∀ i j, Controlled (volume.restrict S) ⊤ b
      (fun h x => η x * delta e h 1 (fun y => g y i j) x))
    (hηdP : ∀ i j k, Controlled (volume.restrict S) 3 b
      (fun h x => η x * delta e h 1 (fun y => P y i j k) x))
    (i j : Fin 3) :
    Controlled (volume.restrict S) 2 b (fun h x => η x *
      (∑ a, ∑ c, (g x)⁻¹ a c * delta e h 1 (fun y => K y a c i j) x)) := by
  have hA (i j) := uniform_const (hg.entry_top hs ho i j)
  have hTA (i j) : Uniform (volume.restrict S) ⊤ (fun h x => (g (x + h • axis e))⁻¹ i j) := by
    simpa using uniform_inverse_shift hg hs ho e 1 i j ⊤
  have hη' : Uniform (volume.restrict S) ⊤ (fun _ => η) := by
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hη.continuousOn
    exact uniform_const (memLp_top_of_bound hη.aestronglyMeasurable C
      ((ae_restrict_mem hs.measurableSet).mono hC))
  have ha₆ := inverse_controlled (p := 6) (by norm_num) hg hs ho hA hTA
    (fun a c => ((hdg a c).mul_left hη').mono hb)
  have haTop := inverse_controlled le_top hg hs ho hA hTA hηdg
  have hQ := first_quadratic (A := fun y => (g y)⁻¹) hA hTA ha₆ hP hTP hηdP i j
  have hR := Controlled.sum (fun a => Controlled.sum
    (fun c => (haTop a c).mul (r := 2) (hTK a c i j)) (by norm_num)) (by norm_num)
  refine ((hQ.const_mul 2).sub hR (by norm_num)).congr ?_
  have he : (fun y => principal (g y)⁻¹ (K y) i j) =ᵐ[volume.restrict (V : Set (X 3))]
      fun y => 2 * Q (g y)⁻¹ (P y) i j := heq.mono fun _ hy => hy i j
  filter_upwards [eventually_delta_eq hs ho he e 1 0] with h he'
  filter_upwards [he'] with x hx
  simp only [zero_smul,add_zero,delta_const_mul,
    principal_identity (fun y => (g y)⁻¹)] at hx
  rw [mul_left_comm,← hx,mul_add]
  simp only [Finset.mul_sum,mul_assoc,add_sub_cancel_right]

end Curvature.RicciCoordinates.Difference
