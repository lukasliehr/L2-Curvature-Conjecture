import Curvature.Optical.Planar.Components.Leaf
import Curvature.Sharp.Setting

/-!
# The component formula on the slab

Step 1 of `st:planar:components`. The connection coefficients of the parallel
frame are smooth on the closed slab, so the component formula defines one
measurable list on the slab. Tonelli's theorem and the estimate on almost
every leaf bound it, and the converse slicing theorem identifies it with the
weak spatial derivative of the component list.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X slab openSlab)
open Sharp.Frame
open Sobolev (axis Gradient HasWeakDeriv)

variable {K T : ℝ} {p q r : ℕ}

namespace Components

section Measurable

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem list_measurable {f : α → ListSpace r}
    (h : ∀ w, AEStronglyMeasurable (fun z => f z w) μ) : AEStronglyMeasurable f μ :=
  (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun w => (h w).aemeasurable).aestronglyMeasurable

theorem rows_measurable {f : α → Gradient 2 (ListSpace r)}
    (h : ∀ i, AEStronglyMeasurable (fun z => f z i) μ) : AEStronglyMeasurable f μ :=
  (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun w => (h w).aemeasurable).aestronglyMeasurable

end Measurable

section Tonelli

variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

private theorem slice_measurable {a : Base → E} (ha : AEStronglyMeasurable a (slab T)) :
    AEStronglyMeasurable (fun t => eLpNorm (fun x => a (t,x)) 2 volume) (Sharp.time T) := by
  have hm := (Sharp.measurable_tx ha.stronglyMeasurable_mk 2).aemeasurable (μ := Sharp.time T)
  refine (hm.congr ?_).aestronglyMeasurable
  have he : ∀ᵐ t ∂Sharp.time T, ∀ᵐ x ∂(volume : Measure X), a (t,x) = ha.mk a (t,x) :=
    Measure.ae_ae_of_ae_prod ha.ae_eq_mk
  exact he.mono fun t ht => (eLpNorm_congr_ae ht).symm

/-- Tonelli's theorem and the triangle inequality in time. -/
theorem slab_bound {g : Base → E} {a : Base → E₁} {b : Base → E₂}
    (hg : AEStronglyMeasurable g (slab T)) (ha : AEStronglyMeasurable a (slab T))
    (hb : AEStronglyMeasurable b (slab T)) {C : ℝ}
    (h : ∀ᵐ t ∂Sharp.time T, eLpNorm (fun x => g (t,x)) 2 volume ≤ ENNReal.ofReal C *
      (eLpNorm (fun x => a (t,x)) 2 volume + eLpNorm (fun x => b (t,x)) 2 volume)) :
    eLpNorm g 2 (slab T) ≤
      ENNReal.ofReal C * (eLpNorm a 2 (slab T) + eLpNorm b 2 (slab T)) := by
  rw [← Sharp.tx_two hg,← Sharp.tx_two ha,← Sharp.tx_two hb]
  let N₁ := fun t => eLpNorm (fun x => a (t,x)) 2 volume
  let N₂ := fun t => eLpNorm (fun x => b (t,x)) 2 volume
  have h₁ : Sharp.tx T 2 2 g ≤ (C.toNNReal : ℝ≥0∞) * eLpNorm (N₁ + N₂) 2 (Sharp.time T) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' h 2
  exact h₁.trans (mul_le_mul_right
    (eLpNorm_add_le (slice_measurable ha) (slice_measurable hb) (by norm_num)) _)

end Tonelli
end Components

namespace Geometry

variable (A : Geometry K T)

/-- The connection coefficients of the parallel frame. -/
def omega (z : Base) (v : X) (i j : Fin 2) : ℝ :=
  (A.P z.1).g z.2 (frameGradient (A.P z.1) (A.e z.1) z.2 v j) (A.e z.1 z.2 i)

theorem omega_smooth (v : X) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => A.omega z v i j) (strip T) := by
  have hd : ContDiffOn ℝ ∞ (fun z : Base => fderiv ℝ (fun y => A.e z.1 y j) z.2) (strip T) :=
    Slab.spatial (f := fun t y => A.e t y j) A.time.1 (A.smooth j)
  have hg : ContDiffOn ℝ ∞ (fun z : Base => frameGradient (A.P z.1) (A.e z.1) z.2 v j)
      (strip T) :=
    (hd.clm_apply contDiffOn_const).add
      ((A.christoffel.clm_apply contDiffOn_const).clm_apply (A.smooth j))
  exact (A.metric.clm_apply hg).clm_apply (A.smooth i)

private theorem slab_measurable {f : Base → ℝ} (hf : ContinuousOn f (strip T)) :
    AEStronglyMeasurable f (slab T) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- Measurability passes from coordinate entries to entries in the parallel frame. -/
theorem entries_measurable {F : SlabField p q}
    (hF : ∀ I J, AEStronglyMeasurable (fun z => Tensor.components basis p q (F z) (I,J))
      (slab T)) : AEStronglyMeasurable (A.entries F) (slab T) := by
  refine Components.list_measurable fun w => ?_
  obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
  have he : (fun z => A.entries F z (words p q (I,J))) =
      fun z : Base => Tensor.components (A.e z.1 z.2) p q (F z) (I,J) := by
    funext z
    exact components_append (A.e z.1 z.2) p q (F z) I J
  rw [he]
  simp_rw [fun z : Base => Tensor.components_transition basis (A.e z.1 z.2) (F z) I J]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact ((slab_measurable (continuousOn_finsetProd _ fun a _ =>
    (A.smooth_dual (I a) (i a)).continuousOn)).mul (slab_measurable
      (continuousOn_finsetProd _ fun a _ => (A.smooth_transition (j a) (J a)).continuousOn))).mul
        (hF i j)

/-- The component formula for the spatial derivative of the component list of `F`,
with `W` in place of the covariant gradient. -/
def componentRows (F : SlabField p q) (W : SlabField p (q+1)) (z : Base) :
    Gradient 2 (ListSpace (p+q)) :=
  WithLp.toLp 2 fun i => A.entries (fun y => Tensor.insert 0 (axis i) (W y)) z +
    Slot.action (A.omega z (axis i)) (A.entries F z)

theorem componentRows_entry (F : SlabField p q) (W : SlabField p (q+1)) (z : Base)
    (i : Fin 2) (w : Word (p+q)) :
    A.componentRows F W z i w = A.entries (fun y => Tensor.insert 0 (axis i) (W y)) z w +
      ∑ l, ∑ c, (A.P z.1).g z.2 (frameGradient (A.P z.1) (A.e z.1) z.2 (axis i) (w l))
        (A.e z.1 z.2 c) * A.entries F z (Function.update w l c) :=
  congrArg (A.entries (fun y => Tensor.insert 0 (axis i) (W y)) z w + ·)
    (Slot.action_apply (A.omega z (axis i)) (A.entries F z) w)

theorem componentRows_measurable {F : SlabField p q} {W : SlabField p (q+1)}
    (hF : AEStronglyMeasurable (A.entries F) (slab T))
    (hW : ∀ I J, AEStronglyMeasurable (fun z => Tensor.components basis p (q+1) (W z) (I,J))
      (slab T)) : AEStronglyMeasurable (A.componentRows F W) (slab T) := by
  refine Components.rows_measurable fun i => ?_
  have h₁ : AEStronglyMeasurable (A.entries fun y => Tensor.insert 0 (axis i) (W y)) (slab T) := by
    refine A.entries_measurable fun I J => ?_
    refine (hW I (Fin.cons i J)).congr (.of_forall fun z => ?_)
    dsimp only
    rw [← LeafSlices.basis_axis,Tensor.insert_basis]
  refine h₁.add (Components.list_measurable fun w => ?_)
  simp_rw [Slot.action_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun c _ => ?_
  exact (slab_measurable (A.omega_smooth (axis i) c (w l)).continuousOn).mul
    ((PiLp.continuous_apply 2 _ _).comp_aestronglyMeasurable hF)

namespace Bulk

variable {A} {F : SlabField p q} (u : A.Bulk F)

theorem rows_slices : ∀ᵐ t ∂Sharp.time T,
    (∀ i, HasWeakDeriv volume ⊤ [axis i] (fun x => A.entries F (t,x))
      (fun x => A.componentRows F u.dx (t,x) i)) ∧
    eLpNorm (fun x => A.componentRows F u.dx (t,x)) 2 volume ≤
      ENNReal.ofReal (firstCost K (p+q)) * (eLpNorm (fun x => A.entries u.dx (t,x)) 2 volume +
        eLpNorm (fun x => A.entries F (t,x)) 2 volume) := by
  have ht : ∀ᵐ t ∂Sharp.time T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [A.bulk_slices u,ht] with t h ht
  have hr := Components.leaf_rows (A.leaf t ht) (h ht)
  have he : eLpNorm (fun x => Tensor.metricNorm ((A.leaf t ht).flat x) (u.dx (t,x))) 2 volume =
      eLpNorm (fun x => A.entries u.dx (t,x)) 2 volume := by
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans ((A.leaf t ht).length_eq x _)
  rw [he] at hr
  exact hr

theorem rows_measurable : AEStronglyMeasurable (A.componentRows F u.dx) (slab T) :=
  A.componentRows_measurable u.value_mem.1 (A.square_entries u.space_mem).1

/-- The bound of the spatial derivative on the slab. -/
theorem rows_bound : eLpNorm (A.componentRows F u.dx) 2 (slab T) ≤
    ENNReal.ofReal (firstCost K (p+q)) *
      (eLpNorm (A.entries u.dx) 2 (slab T) + eLpNorm (A.entries F) 2 (slab T)) :=
  Components.slab_bound u.rows_measurable u.space_mem.1 u.value_mem.1
    (u.rows_slices.mono fun _ h => h.2)

theorem rows_mem : MemLp (A.componentRows F u.dx) 2 (slab T) :=
  ⟨u.rows_measurable,u.rows_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨u.space_mem.2,u.value_mem.2⟩))⟩

/-- The component formula is the weak spatial derivative on the open slab. -/
theorem weak_rows (i : Fin 2) :
    HasWeakDeriv volume (openSlab T) [(0,axis i)] (A.entries F)
      (fun z => A.componentRows F u.dx z i) := by
  have hi : MemLp (fun z => A.componentRows F u.dx z i) 2 (slab T) :=
    memLp_piLp_iff.mp u.rows_mem i
  exact (LeafSlices.space_slices u.value_mem hi (axis i)).mpr
    (u.rows_slices.mono fun _ h => h.1 i)

end Bulk
end Geometry
end Curvature.Optical.Planar
