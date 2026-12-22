import Curvature.Optical.Cylinder.Twisted.Projected
import Curvature.Optical.Cylinder.Twisted.Pointwise
import Curvature.Optical.GoodRows
import Curvature.Optical.GoodRows.Estimate
import Curvature.Bel.Vacuum

/-!
# Curvature rows in the cylinder frame

For `st:first-optical:twisted` take the null frame $(T,e_1,e_2,N)$ on
the parametrized cylinder. The three good rows control the curvature
of the pairs which occur in the projected curl, trace and curvature.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)
open Bel.Null (outgoing incoming axis)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

/-- The all-covariant curvature at one point. -/
def weyl (p : M) : Tensor (TangentSpace I p) 0 4 :=
  letI := tangent_finite I p
  (Tensor.covariantEquiv (TangentSpace I p) 4).symm (A.metric.jet 0 p).toMultilinearMap

theorem weyl_value (p : M) (x y v w : TangentSpace I p) :
    letI := tangent_finite I p
    Bel.value (A.weyl p) x y v w = A.metric.four p x y v w := by
  letI := tangent_finite I p
  rw [Bel.value,weyl,LinearEquiv.apply_symm_apply]
  rfl

theorem weyl_isWeyl {p : M} {b : Basis Slot ℝ (TangentSpace I p)}
    (hb : Observer.LorentzFrame (g p).toBilinForm b 0) (hv : A.metric.ricciJet 0 p = 0) :
    letI := tangent_finite I p
    Bel.IsWeyl (A.metric.toSmoothMetric.flat p) (A.weyl p) := by
  letI := tangent_finite I p
  have he : Bel.entries b (A.weyl p) =
      fun i j k l => A.metric.four p (b i) (b j) (b k) (b l) := by
    funext i j k l
    rw [Bel.entries_apply,A.weyl_value]
  apply Bel.isWeyl_of_entries (b := b) hb
  rw [he]
  exact Bel.vacuum_entries A.metric hb hv

/-- The ordered null frame $(T,e_1,e_2,N)$. -/
def nullTuple (z : Base) : Slot → TangentSpace I (A.Φ z) :=
  ![A.T (A.Φ z),A.spatialFrame 1 z,A.spatialFrame 2 z,A.spatialFrame 0 z]

theorem nullTuple_gram (hz : z ∈ D) (i j : Slot) :
    g (A.Φ z) (A.nullTuple z i) (A.nullTuple z j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  have ht (l) : g (A.Φ z) (A.T (A.Φ z)) (A.spatialFrame l z) = 0 := A.identify_spatial hz _
  have ht' (l) : g (A.Φ z) (A.spatialFrame l z) (A.T (A.Φ z)) = 0 :=
    (A.metric.symm _ _ _).trans (ht l)
  have hh (i j : Fin 3) := A.spatialFrame_ortho hz i j
  fin_cases i <;> fin_cases j
  · exact A.T_unit _
  · exact ht 1
  · exact ht 2
  · exact ht 0
  · exact ht' 1
  · exact hh 1 1
  · exact hh 1 2
  · exact hh 1 0
  · exact ht' 2
  · exact hh 2 1
  · exact hh 2 2
  · exact hh 2 0
  · exact ht' 0
  · exact hh 0 1
  · exact hh 0 2
  · exact hh 0 0

def nullBasis (hz : z ∈ D) : Basis Slot ℝ (TangentSpace I (A.Φ z)) :=
  letI := tangent_finite I (A.Φ z)
  basisOfLinearIndependentOfCardEqFinrank (b := A.nullTuple z) (by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h := congrArg (g (A.Φ z) (A.nullTuple z i)) ha
    simp only [map_sum,map_smul,smul_eq_mul,A.nullTuple_gram hz,mul_ite,mul_zero,
      Fintype.sum_ite_eq,map_zero] at h
    split_ifs at h <;> simpa using h)
    (by rw [tangent_finrank («I» := I),A.dim]; simp [Slot])

theorem nullBasis_apply (hz : z ∈ D) (i : Slot) : A.nullBasis hz i = A.nullTuple z i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i

theorem nullBasis_frame (hz : z ∈ D) :
    Observer.LorentzFrame (g (A.Φ z)).toBilinForm (A.nullBasis hz) 0 := fun i j => by
  rw [A.nullBasis_apply hz,A.nullBasis_apply hz]
  exact A.nullTuple_gram hz i j

/-- The size $|\alpha|+|\beta|+|\rho|+|\sigma|+|\underline\beta|$ on the cylinder. -/
def goodRows (z : Base) : ℝ := by
  classical
  exact if hz : z ∈ D then
    letI := tangent_finite I (A.Φ z)
    GoodRows.magnitude (A.nullBasis hz) (A.metric.toSmoothMetric.flat (A.Φ z)) (A.weyl (A.Φ z))
  else 0

theorem goodRows_eq (hz : z ∈ D) : A.goodRows z =
    letI := tangent_finite I (A.Φ z)
    GoodRows.magnitude (A.nullBasis hz) (A.metric.toSmoothMetric.flat (A.Φ z)) (A.weyl (A.Φ z)) :=
  dif_pos hz

theorem goodRows_nonneg (z : Base) : 0 ≤ A.goodRows z := by
  by_cases hz : z ∈ D
  · letI := tangent_finite I (A.Φ z)
    rw [A.goodRows_eq hz]
    exact GoodRows.magnitude_nonneg _ _ _
  · rw [goodRows,dif_neg hz]

theorem push_frame_zero (hz : z ∈ D) :
    A.push z (A.frame z 0) = A.T (A.Φ z) + A.spatialFrame 0 z :=
  (A.push_generator hz).trans (congrArg (A.T (A.Φ z) + ·) (A.identify_generator z).symm)

theorem push_frame_succ (i : Fin 2) :
    A.push z (A.frame z i.succ) = A.spatialFrame i.succ z :=
  (A.identify_screen z (A.axes z i)).symm

private theorem unit_length (hz : z ∈ D) (i : Slot) :
    GoodRows.length (A.nullBasis hz) (A.nullTuple z i) = 1 := by
  rw [← A.nullBasis_apply hz,GoodRows.length]
  simp [Finsupp.single_apply]

/-- Every curvature pair in the frame $(L,e_1,e_2)$ is a good row. -/
theorem curvature_row (hv : A.metric.ricciJet 0 (A.Φ z) = 0) (hz : z ∈ D) (i j : Fin 3)
    (a b : Slot) :
    |g (A.Φ z) (A.metric.mixed (A.Φ z) (A.push z (A.frame z i)) (A.push z (A.frame z j))
      (A.nullTuple z b)) (A.nullTuple z a)| ≤ 8 * A.goodRows z := by
  letI := tangent_finite I (A.Φ z)
  have hw := A.weyl_isWeyl (A.nullBasis_frame hz) hv
  have hb (i : Fin 2) := GoodRows.bound hw (A.nullBasis_frame hz) i (A.nullTuple z a)
    (A.nullTuple z b)
  simp only [A.unit_length hz,mul_one,← A.goodRows_eq hz,A.weyl_value] at hb
  have h₀ : outgoing (A.nullBasis hz) = A.push z (A.frame z 0) := by
    rw [outgoing,A.nullBasis_apply,A.nullBasis_apply,A.push_frame_zero hz]
    rfl
  have h₁ : axis (A.nullBasis hz) 0 = A.push z (A.frame z 1) := by
    rw [axis,A.nullBasis_apply]
    exact (A.push_frame_succ 0).symm
  have h₂ : axis (A.nullBasis hz) 1 = A.push z (A.frame z 2) := by
    rw [axis,A.nullBasis_apply]
    exact (A.push_frame_succ 1).symm
  have hp (x y v w : TangentSpace I (A.Φ z)) := abs_nonneg (A.metric.four (A.Φ z) x y v w)
  have hn := A.goodRows_nonneg z
  have hs (x v w : TangentSpace I (A.Φ z)) : A.metric.four (A.Φ z) x x v w = 0 := by
    have h := A.metric.four_swap_first (p := A.Φ z) x x v w
    linarith
  rw [← A.metric.lower_mixed]
  have hb₀ := hb 0
  have hb₁ := hb 1
  rw [h₀,h₁,h₂] at hb₀ hb₁
  have hf (x y v w : TangentSpace I (A.Φ z)) :
      |A.metric.four (A.Φ z) x y v w| = |A.metric.four (A.Φ z) y x v w| := by
    rw [A.metric.four_swap_first,abs_neg]
  have hp₀ := hp (A.push z (A.frame z 0)) (incoming (A.nullBasis hz))
    (A.nullTuple z a) (A.nullTuple z b)
  have hp₁ := hp (A.push z (A.frame z 1)) (A.push z (A.frame z 2))
    (A.nullTuple z a) (A.nullTuple z b)
  have hp₂ := hp (A.push z (A.frame z 1)) (A.push z (A.frame z 0))
    (A.nullTuple z a) (A.nullTuple z b)
  have hp₃ := hp (A.push z (A.frame z 2)) (A.push z (A.frame z 0))
    (A.nullTuple z a) (A.nullTuple z b)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,hs,abs_zero]
  · positivity
  · rw [hf]; linarith
  · rw [hf]; linarith
  · linarith
  · positivity
  · linarith
  · linarith
  · rw [hf]; linarith
  · positivity

/-- The normal and temporal pair is half of the pair of null directions. -/
theorem normal_row (hv : A.metric.ricciJet 0 (A.Φ z) = 0) (hz : z ∈ D) (a b : Slot) :
    |g (A.Φ z) (A.metric.mixed (A.Φ z) (A.spatialFrame 0 z) (A.T (A.Φ z))
      (A.nullTuple z b)) (A.nullTuple z a)| ≤ 8 * A.goodRows z := by
  letI := tangent_finite I (A.Φ z)
  have hw := A.weyl_isWeyl (A.nullBasis_frame hz) hv
  have hb := GoodRows.bound hw (A.nullBasis_frame hz) 0 (A.nullTuple z a) (A.nullTuple z b)
  simp only [A.unit_length hz,mul_one,← A.goodRows_eq hz,A.weyl_value] at hb
  have h₀ : outgoing (A.nullBasis hz) = A.T (A.Φ z) + A.spatialFrame 0 z := by
    rw [outgoing,A.nullBasis_apply,A.nullBasis_apply]
    rfl
  have h₁ : incoming (A.nullBasis hz) = A.T (A.Φ z) - A.spatialFrame 0 z := by
    rw [incoming,A.nullBasis_apply,A.nullBasis_apply]
    rfl
  have hs (x v w : TangentSpace I (A.Φ z)) : A.metric.four (A.Φ z) x x v w = 0 := by
    have h := A.metric.four_swap_first (p := A.Φ z) x x v w
    linarith
  have he : A.metric.four (A.Φ z) (outgoing (A.nullBasis hz)) (incoming (A.nullBasis hz))
      (A.nullTuple z a) (A.nullTuple z b) =
        2 * A.metric.four (A.Φ z) (A.spatialFrame 0 z) (A.T (A.Φ z))
          (A.nullTuple z a) (A.nullTuple z b) := by
    have hl (x y : TangentSpace I (A.Φ z)) : A.metric.four (A.Φ z) (x+y) (x-y)
        (A.nullTuple z a) (A.nullTuple z b) = A.metric.four (A.Φ z) x x (A.nullTuple z a)
          (A.nullTuple z b) - A.metric.four (A.Φ z) x y (A.nullTuple z a) (A.nullTuple z b) +
        (A.metric.four (A.Φ z) y x (A.nullTuple z a) (A.nullTuple z b) -
          A.metric.four (A.Φ z) y y (A.nullTuple z a) (A.nullTuple z b)) := by
      simp only [A.metric.lower_mixed,SmoothMetric.mixed,map_add,map_sub,add_apply,sub_apply]
      ring
    rw [h₀,h₁,hl,hs,hs,A.metric.four_swap_first (A.T (A.Φ z)) (A.spatialFrame 0 z)]
    ring
  rw [← A.metric.lower_mixed]
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  have hn := A.goodRows_nonneg z
  have hp (x y v w : TangentSpace I (A.Φ z)) := abs_nonneg (A.metric.four (A.Φ z) x y v w)
  have hp₀ := hp (axis (A.nullBasis hz) 0) (outgoing (A.nullBasis hz)) (A.nullTuple z a)
    (A.nullTuple z b)
  have hp₁ := hp (axis (A.nullBasis hz) 0) (axis (A.nullBasis hz) 1) (A.nullTuple z a)
    (A.nullTuple z b)
  have hp₂ := hp (A.spatialFrame 0 z) (A.T (A.Φ z)) (A.nullTuple z a) (A.nullTuple z b)
  linarith

end Curvature.Optical.Cylinder.Data
