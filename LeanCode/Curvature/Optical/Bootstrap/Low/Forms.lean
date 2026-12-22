import Curvature.Optical.Bootstrap.Face

/-!
# Fixed component maps for trace and trace removal

The metric list is the identity matrix in the transported frame.
All identities use the given sections at the caps.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace Word)
open Heat (Profiles)
open Sobolev (L2Class Hs)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} {ι κ : Type*}

namespace Low

abbrev Pair := ListSpace (0+2)
abbrev Scalar := ListSpace (0+0)

def trace : Pair →L[ℝ] Scalar :=
  LinearMap.toContinuousLinearMap {
    toFun f := WithLp.toLp 2 fun _ => ∑ i, f ![i,i]
    map_add' _ _ := PiLp.ext fun _ => Finset.sum_add_distrib
    map_smul' c f := PiLp.ext fun _ => (Finset.mul_sum Finset.univ (fun i => f ![i,i]) c).symm }

def twice : Pair →L[ℝ] Pair := (2:ℝ) • ContinuousLinearMap.id ℝ _
def minus : Pair →L[ℝ] Pair := -ContinuousLinearMap.id ℝ _

theorem scalar_smooth {u : PlaneEvent → ℝ} (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) :
    Smooth s (scalarField u) := by
  intro i j
  simp only [scalarField,Tensor.scalar_component,LinearEquiv.apply_symm_apply]
  exact hu

theorem pair_ext {F G : Pair} (he : ∀ i j, F ![i,j] = G ![i,j]) : F = G := by
  apply PiLp.ext
  intro k
  have hh : k = ![k 0,k 1] := by funext i; fin_cases i <;> rfl
  rw [hh]
  exact he _ _

end Low

namespace SmallFace

variable (A : SmallFace C p K₀ h η s)

local notation "D" => ClosedData.cylinder 0 s X

theorem trace_list {F : SlabField 0 2} {z : PlaneEvent} (hz : z ∈ D) :
    A.setting.list (scalarField (A.setting.tr F)) z = Low.trace (A.setting.list F z) := by
  apply PiLp.ext
  intro k
  rw [Hodge.Setting.list,Sharp.Frame.components_apply,Tensor.scalar_component,
    scalarField,LinearEquiv.apply_symm_apply,A.setting.tr_eq hz (A.setting.ortho hz)]
  change _ = ∑ i, A.setting.list F z ![i,i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Massive.stf_component (A.family.leaf ⟨z.1,hz.1⟩) z.2 (F z) i i).symm

theorem incoming_list {z : PlaneEvent} (hz : z ∈ D) :
    A.setting.list A.setting.χBar z =
      Low.minus (A.setting.list A.setting.χ z) - Low.twice (A.setting.list A.setting.kP z) := by
  apply Low.pair_ext
  intro i j
  let L := A.family.leaf ⟨z.1,hz.1⟩
  have hh (F : SlabField 0 2) : A.setting.list F z ![i,j] =
      bilinear (F z) (A.setting.e z.1 z.2 i) (A.setting.e z.1 z.2 j) :=
    Massive.stf_component L z.2 (F z) i j
  change _ = -(A.setting.list A.setting.χ z ![i,j]) - 2 * A.setting.list A.setting.kP z ![i,j]
  rw [hh,hh,hh,A.setting.incoming_form hz]

theorem incoming_smooth : Smooth s A.setting.χBar := by
  intro i j
  have he (F : SlabField 0 2) (z : PlaneEvent) :
      Tensor.components basis 0 2 (F z) (i,j) =
        bilinear (F z) (basis (j 0)) (basis (j 1)) := by
    rw [Tensor.components_eq_evaluate,Subsingleton.elim (basis.dualBasis ∘ i) Fin.elim0]
    exact value_two _ _
  refine ((A.broad.χ_smooth i j).neg.sub
    ((contDiffOn_const (c := (2:ℝ))).mul (CutTrace.kP_smooth A.setting i j))).congr ?_
  intro z hz
  change Tensor.components basis 0 2 (A.setting.χBar z) (i,j) =
    - Tensor.components basis 0 2 (A.setting.χ z) (i,j) -
      2 * Tensor.components basis 0 2 (A.setting.kP z) (i,j)
  rw [he,he,he,A.setting.incoming_form hz]

theorem tauBar_smooth : ContDiffOn ℝ ∞ A.tauBar D := by
  have hi := A.assumptions.incoming_smooth (CutTrace.rows A.setting)
  refine (ContDiffOn.sum (s := Finset.univ) (fun i _ => hi i i)).congr ?_
  exact fun z hz => A.setting.tr_eq hz (A.setting.ortho hz) _

def removed (F : SlabField 0 2) : SlabField 0 2 := fun z =>
  F z - ((1/2:ℝ) * A.setting.tr F z) • A.setting.metric z

theorem removed_smooth {F : SlabField 0 2} (hf : Smooth s F)
    (ht : ContDiffOn ℝ ∞ (A.setting.tr F) D) : Smooth s (A.removed F) := by
  intro i j
  have hm : Smooth s A.setting.metric := by
    intro I J
    simp only [Hodge.Geometry.metric,Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
    exact (A.setting.γ_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  simp only [removed,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact (hf i j).sub (((contDiffOn_const (c := (1/2:ℝ))).mul ht).mul (hm i j))

end SmallFace
end Curvature.Optical.Bootstrap
