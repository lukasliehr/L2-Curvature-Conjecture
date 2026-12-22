import Curvature.Geometry.OpticalBasic.Frame.Extend
import Curvature.Geometry.OpticalBasic.Pairing

/-!
# Smooth screen frames and their connection coefficients

Part (5) of `st:geometry:optical-basic`. The construction includes the
rank-zero case. Both the expansion and the skew symmetry hold in every
ambient direction, in particular along the optical generator.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [DecidableEq ι] {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable [Fintype ι]

structure IsFrame (X : ι → TangentField E M) : Prop where
  vector : ∀ i, s.IsVector (X i)
  ortho : ∀ q ∈ U, ∀ i j, g q (X i q) (X j q) = if i = j then 1 else 0
  rank : Fintype.card ι = finrank ℝ E - 2

theorem local_frame (hp : p ∈ U) :
    ∃ (W : Set M) (ho : IsOpen W) (hw : W ⊆ U)
      (X : Fin (finrank ℝ E - 2) → TangentField E M),
      p ∈ W ∧ (s.restrict ho hw).IsFrame X := by
  letI := tangent_finite I p
  have hh := (s.validAt hp).ortho
  rw [tangent_finrank («I» := I) p] at hh
  obtain ⟨b,hb⟩ := hh
  obtain ⟨W,ho,hw,X,hp',hX,hXX⟩ := s.extend_ortho hp b hb Finset.univ
  exact ⟨W,ho,hw,X,hp',fun i => (hX i (Finset.mem_univ _)).1,
    fun q hq i j => hXX q hq i (Finset.mem_univ _) j (Finset.mem_univ _),Fintype.card_fin _⟩

def omega (X : ι → TangentField E M) (Z : TangentField E M) (i j : ι) (p : M) : ℝ :=
  g p (s.vectorDerivative Z (X i) p) (X j p)

namespace IsFrame

variable {s} {X : ι → TangentField E M} (h : s.IsFrame X)
include h

theorem basis_at (hp : p ∈ U) :
    ∃ b : Basis ι ℝ (s.fibre p).plane, Observer.OrthoFrame (s.fibre p).gamma b ∧
      ∀ i, (b i).val = X i p := by
  letI := tangent_finite I p
  let v : ι → (s.fibre p).plane := fun i => ⟨X i p,(h.vector i).2 p hp⟩
  have he (i j) : (s.fibre p).gamma (v i) (v j) = if i = j then 1 else 0 := h.ortho p hp i j
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hx := congrArg ((s.fibre p).gamma (v i)) hc
    simpa only [map_sum,map_smul,he,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq,map_zero] using hx
  have hn : Fintype.card ι = finrank ℝ (s.fibre p).plane := by
    rw [(s.validAt hp).finrank_plane,tangent_finrank,h.rank]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hi hn,?_,?_⟩
  · intro i j
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    exact he i j
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem smooth_omega {Z : TangentField E M} (hZ : SmoothOn Z U) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (s.omega X Z i j) U :=
  smooth_pair hg s.isOpen (s.isVector_derivative hZ (h.vector i)).1 (h.vector j).1

theorem skew (hp : p ∈ U) (Z : TangentField E M) (i j : ι) :
    s.omega X Z i j p = -s.omega X Z j i p := by
  have he : (fun q => g q (X i q) (X j q)) =ᶠ[𝓝 p] fun _ => if i = j then (1:ℝ) else 0 :=
    (s.isOpen.eventually_mem hp).mono fun q hq => h.ortho q hq i j
  have ht := s.vector_pair (h.vector i) (h.vector j) hp Z
  rw [hg.symm p (X i p)] at ht
  apply eq_neg_of_add_eq_zero_left
  refine ht.symm.trans ?_
  change mfderiv I 𝓘(ℝ,ℝ) _ p (Z p) = 0
  rw [he.mfderiv_eq,mfderiv_const]
  rfl

theorem expansion (hp : p ∈ U) (Z : TangentField E M) (i : ι) :
    s.vectorDerivative Z (X i) p = ∑ j, s.omega X Z i j p • X j p := by
  obtain ⟨b,hb,hx⟩ := h.basis_at hp
  let v : (s.fibre p).plane := ⟨s.vectorDerivative Z (X i) p,(s.validAt hp).proj_mem _⟩
  have he := congrArg (s.fibre p).plane.subtype (b.sum_repr v).symm
  rw [map_sum] at he
  refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,← hb.coord]
  change g p (s.vectorDerivative Z (X i) p) (b j).val • (b j).val = _
  rw [hx]
  rfl

end IsFrame
end Curvature.Optical.ScreenField
