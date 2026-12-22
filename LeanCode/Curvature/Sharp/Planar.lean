import Curvature.Sharp.Planar.Basic

/-!
# Measurability in the planar norm definitions

The derivative is the true spatial tensor derivative obtained from the
leaf connection. To obtain joint regularity we evaluate the slot formula
in the fixed frame, using the spatial derivative on each leaf also at
both time caps.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

open SlabField (coordinate)
open Sobolev (L2Class axis)

variable {K T t : ℝ} {p q : ℕ}

local notation "D" => Set.prod (Icc (0:ℝ) T) (univ : Set X)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

namespace Slab

variable (A : Slab K T)

theorem gradient_entry (F : SlabField p q) (z : ℝ × X) (I : Word p) (J : Word (q+1)) :
    Tensor.components basis p (q+1) (Frame.spatialField A F z) (I,J) =
      Tensor.covar (Spatial.gamma (A.P z.1) z.2 (basis (J 0)))
        (Spatial.array basis (F z))
        (Spatial.directional (fun x => F (z.1,x)) z.2 (basis (J 0))) I (Fin.tail J) := by
  have he := Tensor.insert_basis basis (Frame.spatialField A F z) (J 0) I (Fin.tail J)
  rw [Fin.cons_self_tail,gradient_insert] at he
  rw [← he,← Spatial.spatial_array (A.P z.1) (fun y => F (z.1,y)) z.2 (basis (J 0))]
  rfl

theorem smooth_gradient {F : SlabField p q} (hf : Smooth T F) :
    Smooth T (Frame.spatialField A F) := by
  intro I J
  have hc (i j) : ContDiffOn ℝ ∞ (fun z : ℝ × X =>
      Spatial.gamma (A.P z.1) z.2 (basis (J 0)) i j) D := by
    simp only [Spatial.gamma,Tensor.frameMatrix_apply]
    exact (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((A.christoffel.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  simp only [A.gradient_entry,Tensor.covar_apply,Spatial.array,Spatial.directional,Matrix.of_apply]
  refine ContDiffOn.sub (ContDiffOn.add ?_ ?_) ?_
  · exact (Slab.spatial (f := fun t x => Tensor.components basis p q (F (t,x)) (I,Fin.tail J))
      A.time.1 (hf _ _)).clm_apply contDiffOn_const
  · exact ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => (hc _ _).mul (hf _ _)
  · exact ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => (hc _ _).mul (hf _ _)

theorem smooth_multiplier (a b : Fin 2) : ContDiff ℝ ∞ (A.initialMultiplier a b) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr A.time.1.le
  have hg : ContDiff ℝ ∞ (fun x => (A.P 0).g x) :=
    contDiffOn_univ.mp (A.metric.comp (f := fun x => (0,x))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨h₀,hx⟩)
  exact (hg.clm_apply contDiff_const).clm_apply (A.smooth_at h₀ b)

theorem measurable_length {F : SlabField p q} (hf : Smooth T F) :
    Measurable fun z : ↥D => A.magnitude F z.val :=
  A.measurable_magnitude F fun I J => (hf I J).continuousOn.restrict.measurable

theorem measurable_energy (C : TimeConnection A) {F : SlabField p q} (hf : Smooth T F) :
    (Measurable fun z : ↥D => A.magnitude (C.D F) z.val) ∧
    (Measurable fun z : ↥D => A.magnitude (Frame.spatialField A F) z.val) ∧
    (Measurable fun z : ↥D => A.magnitude F z.val) ∧
    (Measurable fun z : ↥D => A.entries F z.val) :=
  ⟨A.measurable_length (C.regular hf),A.measurable_length (A.smooth_gradient hf),
    A.measurable_length hf,A.measurable_entries F fun I J =>
      (hf I J).continuousOn.restrict.measurable⟩

theorem measurable_coordinates (C : TimeConnection A) (a b : Fin 2) :
    (Measurable fun z : ↥D => A.magnitude (coordinate a) z.val) ∧
    (Measurable fun z : ↥D => A.magnitude (Frame.spatialField A (coordinate a)) z.val) ∧
    (Measurable fun z : ↥D => A.magnitude (C.D (coordinate a)) z.val) ∧
    Measurable (fderiv ℝ (A.initialMultiplier a b)) := by
  obtain ⟨ht,hg,hm,_⟩ := A.measurable_energy C (SlabField.smooth_coordinate a)
  exact ⟨hm,hg,ht,((A.smooth_multiplier a b).continuous_fderiv (by simp)).measurable⟩

end Slab
end Curvature.Sharp.Frame
