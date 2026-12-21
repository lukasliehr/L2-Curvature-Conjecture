import Curvature.Regional.Contraction.Faces
import Curvature.Regional.Contraction.Error

/-!
# Restricted contraction for one connection entry

Lemma `st:scalar-region:contraction`. Only the three potential
components at the chosen matrix indices enter. Their label spaces,
measures, phase families and time intervals may differ. The estimate
uses the actual supremum of the spatial slice norms and a common
bound for the three projected fluxes.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional.Contraction
open Cartan (ReferenceSlab PhaseFamily Coefficients Potential)
open ScalarRegion (cutDerivative projection SmoothNear normalEntry)
open WeylArray (epsilon)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {K : Type*} {z : K → M → ℝ} {D : Set M}

def entryField (C : Setting I g t) (u v : Slot) (z : K → M → ℝ) (p : M) :=
  pair (fun i => C.A i.succ p u v) (gradient C z p)

def secondField (C : Setting I g t) (j : Spatial) (z : K → M → ℝ) (p : M) :=
  pair (fun i => C.k i j p) (gradient C z p)

theorem second_eq (C : Setting I g t) (j : Spatial) (z : K → M → ℝ) :
    secondField C j z = -entryField C 0 j.succ z := by
  funext p
  ext l
  simp only [secondField,entryField,Pi.neg_apply,PiLp.neg_apply,pair_apply,
    (C.boost_entries _ _ _).1,neg_mul,Finset.sum_neg_distrib,neg_neg]

variable [Fintype K]

omit [Fintype K] in
theorem decomposition (C : Setting I g t) (B : Potential I M) (u v : Slot) (z : K → M → ℝ) :
    entryField C u v z =
      (fun p => ∑ k, term C z k (fun y => B.B k y u v) p) + remainder C B z u v := by
  funext p
  have ht (k : Spatial) : term C z k (fun y => B.B k y u v) p =
      pair (rotate k (C.d (fun y => B.B k y u v) p)) (gradient C z p) :=
    combine k _ (fun i => Connection.D I (C.e i) (fun y => B.B k y u v) p)
  ext l
  rw [Pi.add_apply,PiLp.add_apply,sum_apply]
  simp only [ht,entryField,remainder,pair_apply]
  rw [Finset.sum_comm (f := fun k i =>
    rotate k (C.d (fun y => B.B k y u v) p) i * gradient C z p l i),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← add_mul,Potential.error,Matrix.sub_apply,Potential.curl_entry]
  simp only [rotate]
  rw [Finset.sum_comm (f := fun k j => epsilon i j k * C.d (fun y => B.B k y u v) p j)]
  rw [add_comm,sub_add_cancel]

theorem term_continuous (C : Setting I g t) (B : Potential I M)
    (u v : Slot) (hz : SmoothNear I D z) (k : Spatial) :
    ContinuousOn (term C z k (fun y => B.B k y u v)) D := by
  exact continuousOn_finsetSum _ fun i _ =>
    ((B.smooth k u v).directional (C.smooth i)).mdifferentiable.continuous.continuousOn.smul
      (weights_continuous C hz k i)

variable {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {h : ReferenceSlab C J a b Φ}

variable [MeasurableSpace E] [BorelSpace E] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)
    (B : Potential I M) {C₀ : ℝ} {Γ : Spatial → Type*} [∀ k, MeasurableSpace (Γ k)]
    {ν : ∀ k, Measure (Γ k)}
    (P : ∀ k, PhaseFamily h C₀ (ν k)) (c : ∀ k, Coefficients (ν k))
    {H₁ N E₁ F : ℝ≥0∞}

/-- Take H₁ = Mη and N = Mη². A bound for the sum over all
matrix entries also bounds every single-entry sum. -/
theorem entry (u v : Slot)
    (hr : ∀ k, (P k).Represents e (c k) J.carrier (fun y => B.B k y u v))
    (hD : IsCompact D) (hz : SmoothNear I D z)
    (hb : (∑ k, (c k).budget) ≤ H₁) (hn : mixedError h B ≤ N)
    (he : spatialEnergy h D z ≤ E₁) (hf : ∀ k, projectedFlux (P k) D z ≤ F) :
    eLpNorm (entryField C u v z) 2 ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * H₁ * F + N * E₁ := by
  have hm (k) := (term_continuous C B u v hz k).aestronglyMeasurable
    (μ := h.spacetime e) hD.measurableSet
  have hi := Finset.aestronglyMeasurable_fun_sum Finset.univ (fun k _ => hm k)
  have hj := (remainder_continuous C B u v hz).aestronglyMeasurable
    (μ := h.spacetime e) hD.measurableSet
  rw [decomposition C B u v z]
  refine (eLpNorm_add_le hi hj (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add ?_
    ((error_bound e h B u v hD.measurableSet hz).trans (mul_le_mul' hn he)))
  refine (Background.finite_triangle (fun k _ => hm k) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hb _) _)
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => term_bound e (hr k) hD hz k (hf k)

theorem second (j : Spatial)
    (hr : ∀ k, (P k).Represents e (c k) J.carrier (fun y => B.B k y 0 j.succ))
    (hD : IsCompact D) (hz : SmoothNear I D z)
    (hb : (∑ k, (c k).budget) ≤ H₁) (hn : mixedError h B ≤ N)
    (he : spatialEnergy h D z ≤ E₁) (hf : ∀ k, projectedFlux (P k) D z ≤ F) :
    eLpNorm (secondField C j z) 2 ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * H₁ * F + N * E₁ := by
  rw [second_eq,eLpNorm_neg]
  exact entry e B P c 0 j.succ hr hD hz hb hn he hf

end Curvature.Regional.Contraction
