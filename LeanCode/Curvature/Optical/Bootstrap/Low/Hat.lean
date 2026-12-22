import Curvature.Optical.Bootstrap.Low.Forms
import Curvature.Geometry.OpticalBasic.Connection.Temporal

/-!
# Symmetric trace-free images including the caps

On interior slices symmetry of the incoming form follows from that
of the two second forms. Its continuous frame entries extend this
identity to both caps. Symmetrization before trace subtraction then
agrees with the given hats in the full component lists.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SmallFace

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ ListSpace Word)
open Heat (Profiles)
open Sobolev (L2Class Hs)
open CutTrace (second)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} {ι κ : Type*}
    (A : SmallFace C p K₀ h η s) {z : PlaneEvent}

local notation "D" => ClosedData.cylinder 0 s X

theorem outgoing_symm (hz : z ∈ D) (i j : Fin 2) :
    second A.setting A.setting.χ i j z = second A.setting A.setting.χ j i z :=
  A.setting.P.χ_symm (A.setting.on_face hz) _ _

theorem incoming_symm (hz : z ∈ D) (i j : Fin 2) :
    second A.setting A.setting.χBar i j z = second A.setting A.setting.χBar j i z := by
  let U := Ioo 0 s ×ˢ (univ : Set X)
  have hc : z ∈ closure U := by
    rw [show U = _ from rfl,closure_prod_eq,closure_Ioo A.duration.ne,closure_univ]
    exact hz
  have hsub : U ⊆ D := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hh := A.assumptions.incoming_smooth (CutTrace.rows A.setting)
  apply sub_eq_zero.mp
  apply ((((hh i j).continuousOn _ hz).sub ((hh j i).continuousOn _ hz)).mono
    hsub).eq_const_of_mem_closure hc
  intro y hy
  let E := A.setting.e y.1 y.2
  have ht : (A.setting.Φ y).1 ∈ Ioo 0 s := hy.1
  have hk : bilinear (A.setting.kP y) (E i) (E j) = bilinear (A.setting.kP y) (E j) (E i) := by
    rw [Hodge.Geometry.kP,bilinear_ofBilinear,bilinear_ofBilinear]
    change A.setting.d.k (A.setting.Φ y) (A.setting.Z y (E i)) (A.setting.Z y (E j)) =
      A.setting.d.k (A.setting.Φ y) (A.setting.Z y (E j)) (A.setting.Z y (E i))
    rw [A.setting.d.k_interior ht,A.setting.d.k_interior ht]
    exact Phase.spatial_second_symm A.setting.d.ambient ⟨_,ht⟩ _ _ _
  apply sub_eq_zero.mpr
  unfold second
  rw [A.setting.incoming_form (hsub hy),A.setting.incoming_form (hsub hy),
    A.setting.P.χ_symm (A.setting.on_face (hsub hy)),hk]

theorem removed_list {F : SlabField 0 2} (hz : z ∈ D)
    (hs : ∀ i j, second A.setting F i j z = second A.setting F j i z) :
    A.setting.list (A.removed F) z = Massive.stfProject ℝ (A.setting.list F z) := by
  let e := A.setting.e z.1 z.2
  have hh (G : SlabField 0 2) (i j) : A.setting.list G z ![i,j] =
      bilinear (G z) (e i) (e j) :=
    Massive.stf_component (A.family.leaf ⟨z.1,hz.1⟩) z.2 (G z) i j
  apply Low.pair_ext
  intro i j
  have hs' : bilinear (F z) (e j) (e i) = bilinear (F z) (e i) (e j) := hs j i
  have he : A.setting.γ z (e i) (e j) = if i = j then 1 else 0 := A.setting.ortho hz i j
  rw [Massive.stfProject_apply]
  simp only [hh,hs']
  have hu : bilinear (A.removed F z) (e i) (e j) =
      bilinear (F z) (e i) (e j) -
        (1/2 * A.setting.tr F z) * A.setting.γ z (e i) (e j) := by
    rw [← A.setting.metric_apply]
    simp only [removed,bilinear_apply,value,map_sub,map_smul,smul_eq_mul]
  rw [hu,A.setting.tr_eq hz (A.setting.ortho hz),he]
  split <;> ring

set_option maxRecDepth 4096 in
theorem hats (hz : z ∈ D) : A.setting.list A.H z ∈ Massive.stf ℝ ∧
    A.setting.list A.HBar z ∈ Massive.stf ℝ := by
  change A.setting.list (A.removed A.setting.χ) z ∈ Massive.stf ℝ ∧
    A.setting.list (A.removed A.setting.χBar) z ∈ Massive.stf ℝ
  rw [A.removed_list hz (A.outgoing_symm hz),A.removed_list hz (A.incoming_symm hz)]
  exact ⟨Massive.stfProject_mem _ _,Massive.stfProject_mem _ _⟩

end Curvature.Optical.Bootstrap.SmallFace
