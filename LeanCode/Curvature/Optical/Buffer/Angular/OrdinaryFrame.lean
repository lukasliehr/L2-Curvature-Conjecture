import Curvature.Optical.Buffer.Angular.OrdinaryLengths
import Curvature.Optical.FixedFace.Broad.Continuity

/-!
# Pointwise estimates of the ordinary fields in an adapted frame

For `st:fd115-1:ordinary`. In the observer orthonormal basis `T,e₁,e₂,N` the slice gradient of a
function splits into its section differential and `(Lf-Bf)/2`, the observer length of a differential
into the section, L and B parts, and the slice tensor k into `k_P`, `κ` and `δ`. With
`d_Pb = b(ζ-κ)`, `a_P = κ-κ̄`, `δ = (ν+d)/2`, `a_N = (ν-d)/2` and Cauchy–Schwarz for the trace this
bounds the slice lengths by those of the screen fields.
-/

open Finset Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form Lin)
open PhaseSlab (observer vsize)

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D} {θ : Sphere}
    {p : ℝ × Space}

theorem root_two_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    c ≤ a + b := by nlinarith [mul_nonneg ha hb]

/-- An observer orthonormal basis `T,e₁,e₂,N` adapted to the phase. -/
structure Adapted (P : SpherePhase D) (θ : Sphere) (p : ℝ × Space)
    (b : Basis (Fin 4) ℝ (ℝ × Space)) : Prop where
  time : b 0 = D.T p
  normal : b 3 = P.N p θ
  pair : P.ScreenPair p θ (axis b)
  ortho : Observer.OrthoFrame (observer D p).toBilinForm b

variable (hp : p.1 ∈ J.carrier)

include hp in
theorem exists_adapted (P : SpherePhase D) (θ : Sphere) : ∃ b, Adapted P θ p b := by
  obtain ⟨b,h₀,h₃,hb,ho⟩ := FixedFace.observer_frame (P := P) hp (mem_univ θ)
  exact ⟨b,h₀,h₃,hb,ho⟩

namespace Adapted

variable {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b)
include hp hb

theorem one_sq (α : Lin (ℝ × Space) ℝ) :
    PhaseSlab.size D p (one α) ^ 2 = ∑ i, α (b i) ^ 2 := by
  rw [PhaseSlab.size_sq D hp hb.ortho]
  refine ((Equiv.funUnique (Fin 1) (Fin 4)).sum_comp fun i => ‖α (b i)‖ ^ 2).trans ?_
  exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs,sq_abs]

theorem two_sq (S : Form (ℝ × Space)) :
    PhaseSlab.size D p (two S) ^ 2 = ∑ i, ∑ j, S (b i) (b j) ^ 2 := by
  rw [PhaseSlab.size_sq D hp hb.ortho]
  refine ((finTwoArrowEquiv (Fin 4)).sum_comp fun x => ‖S (b x.1) (b x.2)‖ ^ 2).trans ?_
  rw [Fintype.sum_prod_type' fun i j => ‖S (b i) (b j)‖ ^ 2]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Real.norm_eq_abs,sq_abs]

/-- The squared induced norm of a covector. -/
theorem screen_one (α : Lin (ℝ × Space) ℝ) :
    P.size p θ (one α) ^ 2 = α (b 1) ^ 2 + α (b 2) ^ 2 := by
  rw [hb.pair.size_one hp (mem_univ θ),Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  rfl

/-- The squared induced norm of a bilinear form. -/
theorem screen_two (S : Form (ℝ × Space)) : P.size p θ (two S) ^ 2 =
    S (b 1) (b 1) ^ 2 + S (b 1) (b 2) ^ 2 + S (b 2) (b 1) ^ 2 + S (b 2) (b 2) ^ 2 := by
  rw [hb.pair.size_two hp (mem_univ θ),Real.sq_sqrt (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  exact (add_assoc _ _ _).symm

theorem fix_one : P.proj p θ (b 1) = b 1 := hb.pair.fix hp (mem_univ θ) 0
theorem fix_two : P.proj p θ (b 2) = b 2 := hb.pair.fix hp (mem_univ θ) 1

omit hb in
theorem fst_of {X : ℝ × Space} (h : D.metric p (D.T p) X = 0) : X.1 = 0 := by
  rw [PhaseSlab.T_pair D hp,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (D.positive p.1 hp p.2).ne'

omit hp in
theorem spatial_zero : spatial (b 0) = 0 := by
  rw [hb.time]
  exact Prod.ext rfl rfl

theorem spatial_one : spatial (b 1) = b 1 :=
  Prod.ext (fst_of hp ((P.mem_plane).mp (hb.pair.mem 0)).1).symm rfl

theorem spatial_two : spatial (b 2) = b 2 :=
  Prod.ext (fst_of hp ((P.mem_plane).mp (hb.pair.mem 1)).1).symm rfl

omit hp in
theorem spatial_three : spatial (b 3) = b 3 := by
  rw [hb.normal]
  exact Prod.ext rfl rfl

/-- `|∇f|² = |d_Pf|² + (Nf)²`. -/
theorem gradient_sq {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f) :
    D.length p (D.grad p f) ^ 2 =
    P.size p θ (one (P.gradP θ f p)) ^ 2 + diff J f p (P.N p θ) ^ 2 := by
  have h (X : ℝ × Space) : observer D p ((0:ℝ),D.grad p f) X = diff J f p (spatial X) := by
    rw [PhaseSlab.observer_split D hp,mul_zero,zero_mul,zero_add]
    exact (D.grad_pair hp f X.2).trans (PhaseSlab.diff_slice hf hp D X.2).symm
  have hg (X : ℝ × Space) : P.gradP θ f p X = diff J f p (P.proj p θ X) := rfl
  rw [← PhaseSlab.vsize_slice D hp,PhaseSlab.vsize_flat D hp,hb.one_sq hp,Fin.sum_univ_four,
    h,h,h,h,hb.spatial_zero,hb.spatial_one hp,hb.spatial_two hp,hb.spatial_three,
    hb.screen_one hp,hg,hg,hb.fix_one hp,hb.fix_two hp,map_zero,hb.normal]
  ring

/-- `|df|² = |d_Pf|² + (|Lf|²+|Bf|²)/2` for the observer length. -/
theorem differential_sq (f : ℝ × Space → ℝ) : PhaseSlab.size D p (one (diff J f p)) ^ 2 =
    P.size p θ (one (P.gradP θ f p)) ^ 2 +
      (diff J f p (P.L p θ) ^ 2 + diff J f p (P.B p θ) ^ 2) / 2 := by
  have hg (X : ℝ × Space) : P.gradP θ f p X = diff J f p (P.proj p θ X) := rfl
  rw [hb.one_sq hp,Fin.sum_univ_four,hb.screen_one hp,hg,hg,hb.fix_one hp,hb.fix_two hp,
    hb.normal,hb.time,PositivePhase.L,PositivePhase.B,map_add,map_sub]
  ring

end Adapted

end Curvature.Optical.Buffer
