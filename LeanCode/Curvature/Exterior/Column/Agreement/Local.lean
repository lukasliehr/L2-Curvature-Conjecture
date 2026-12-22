import Curvature.Exterior.Column.Maps
import Curvature.Einstein.BottomConstraints.Slices
import Curvature.Registration.SegmentJet.Equation

/-!
# Initial jets and isometric extensions on a column

Step 3 of `st:fd094-1:comparison`. The identity on the bottom face
determines the three spatial columns. The equality of pushed normals
determines the remaining column because the lapse is positive.
The metric identity of each extension is required only on its original
side, including the boundary.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector point spacePart)
open Einstein.BottomConstraints (Data domain mem_domain NormalExtension ambient domain_unique)
open Sobolev (axis)

variable {f : Fields} {τ : ℝ} {G : X → Chart.Form X} {V : Set X}
    {U U' : Set SpatialVector} {F F' : X → X}

def JetAgreement (f : Fields) (U U' : Set SpatialVector) (F F' : X → X) (z : X) : Prop :=
  F z = F' z ∧ fderivWithin ℝ F (domain f.S U) z = fderivWithin ℝ F' (domain f.S U') z

variable (d : Data f.S univ f.n f.g) (ho : IsOpen U) (ho' : IsOpen U')
    (hm : Chart.IsMetricOn G V) (ht : target τ ⊆ V) (h : Piece f U G τ F)
    (h' : Piece f U' G τ F')

include d ho h

private theorem bottom_spatial {x : SpatialVector} (hx : x ∈ U) (w : SpatialVector) :
    fderivWithin ℝ F (domain f.S U) (point 0 x) (point 0 w) = point 0 w := by
  have hg := Registration.Scalar.smooth_of_germs h.extendsAt
  have hi : MapsTo (point 0) U (domain f.S U) :=
    fun _ hy => mem_domain.mpr ⟨left_mem_Icc.mpr d.duration.le,hy⟩
  have hd := (hg.differentiableOn (by simp) _ (hi hx)).hasFDerivWithinAt
  have hp := Einstein.BottomConstraints.inclusion_derivative 0 x
  have hf := (hd.comp x hp.hasFDerivWithinAt hi).hasFDerivAt (ho.mem_nhds hx)
  have he : F ∘ point 0 =ᶠ[𝓝 x] point 0 := (ho.eventually_mem hx).mono h.bottom
  exact DFunLike.congr_fun (hf.unique (hp.congr_of_eventuallyEq he)) w

include ho' h' in
theorem bottom_jet {x : SpatialVector} (hx : x ∈ U ∩ U') :
    JetAgreement f U U' F F' (point 0 x) := by
  refine ⟨(h.bottom x hx.1).trans (h'.bottom x hx.2).symm,?_⟩
  have hn := d.positive (point 0 x) (mem_domain.mpr ⟨left_mem_Icc.mpr d.duration.le,mem_univ _⟩)
  have ht₀ : (axis 0 : X) = f.n (point 0 x) • f.T (point 0 x) :=
    (smul_inv_smul₀ hn.ne' _).symm
  have he : fderivWithin ℝ F (domain f.S U) (point 0 x) (axis 0) =
      fderivWithin ℝ F' (domain f.S U') (point 0 x) (axis 0) := by
    rw [ht₀,map_smul,map_smul]
    exact congrArg (f.n (point 0 x) • ·) ((h.initial x hx.1).trans (h'.initial x hx.2).symm)
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • axis 0 + point 0 (spacePart v) := by
    ext i
    cases i using Fin.cases <;> simp [axis,spacePart]
  rw [hv,map_add,map_add,map_smul,map_smul,he,bottom_spatial d ho h hx.1,
    bottom_spatial d ho' h' hx.2]

include hm ht in
theorem Piece.pullback {x : X} (hx : x ∈ domain f.S U)
    (A : NormalExtension f.S univ f.n f.g) (ha : x ∈ A.V) :
    ∃ (φ : X → X) (W : Set X), x ∈ W ∧ W ⊆ A.V ∧
      Chart.MetricPullbackOn φ (ambient A.N A.G) G (domain f.S U ∩ W) W V ∧
      EqOn φ F (domain f.S U ∩ W) ∧
      EqOn (fderiv ℝ φ) (fderivWithin ℝ F (domain f.S U)) (domain f.S U ∩ W) := by
  obtain ⟨φ,D,hd,hx',hφ,he⟩ := h.extendsAt x hx
  let W := D ∩ A.V
  have hw : IsOpen W := hd.inter A.openSet
  have hu := domain_unique d.duration ho
  have he' : EqOn φ F (domain f.S U ∩ W) := fun _ hy => he ⟨hy.1,hy.2.1⟩
  have hf : EqOn (fderiv ℝ φ) (fderivWithin ℝ F (domain f.S U)) (domain f.S U ∩ W) := by
    intro y hy
    have hh := he'.eventuallyEq_of_mem (inter_mem (self_mem_nhdsWithin (a := y))
      (mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hy.2)))
    rw [← hh.fderivWithin_eq_of_mem hy.1]
    exact (fderivWithin_eq_fderiv (hu y hy.1)
      ((hφ.contDiffAt (hd.mem_nhds hy.2.1)).differentiableAt (by simp))).symm
  refine ⟨φ,W,⟨hx',ha⟩,inter_subset_right,⟨A.metric.mono hw inter_subset_right,hm,
    hφ.mono inter_subset_left,hu.inter hw,inter_subset_right,?_,rfl,?_⟩,he',hf⟩
  · intro y hy
    rw [he' hy]
    exact ht (h.into hy.1)
  · intro y hy v w
    rw [he' hy,hf hy,A.agree ⟨⟨hy.1.1,mem_univ _⟩,hy.2.2⟩]
    exact h.metric _ hy.1 v w

end Curvature.Exterior.Column
