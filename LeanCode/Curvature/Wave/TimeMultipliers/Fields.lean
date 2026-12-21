import Curvature.Wave.TimeMultipliers.Mixed

/-!
# Smooth fields with bounded spatial derivatives through a fixed order

For `st:fm020-2:time-multipliers`, realize the subspace in one space
of bounded continuous functions on pairs of a multi-index and a spatial
point. This gives exactly the maximum of the spatial supremum norms,
without asking for any bound above the specified order.
-/

open Filter Set
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace Curvature.Wave

open Sobolev

abbrev SpatialIndex (d m : ℕ) := ↥(indices d m)

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Eucl d → E}

private theorem smooth_derivative (hf : ContDiff ℝ ∞ f) (α : MultiIndex d) :
    ContDiff ℝ ∞ (Mixed.derivs axis α f) :=
  contDiffOn_univ.mp (Mixed.smooth_derivs _ hf.contDiffOn isOpen_univ _)

private theorem partial_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : MultiIndex d) :
    Mixed.derivs axis α (f+g) = Mixed.derivs axis α f + Mixed.derivs axis α g := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    funext x
    rw [Pi.add_apply, Mixed.derivs_step _ (show ContDiff ℝ ∞ (f+g) from hf.add hg).contDiffOn isOpen_univ _ _ (mem_univ _),
      Mixed.derivs_step _ hf.contDiffOn isOpen_univ _ _ (mem_univ _),
      Mixed.derivs_step _ hg.contDiffOn isOpen_univ _ _ (mem_univ _), ih,
      fderiv_add ((smooth_derivative hf α).differentiable (by simp) _)
        ((smooth_derivative hg α).differentiable (by simp) _)]
    rfl

private theorem partial_smul (hf : ContDiff ℝ ∞ f) (c : ℝ) (α : MultiIndex d) :
    Mixed.derivs axis α (c • f) = c • Mixed.derivs axis α f := by
  induction α using Mixed.index_induction with
  | base => simp
  | step α i ih =>
    funext x
    rw [Pi.smul_apply, Mixed.derivs_step _ (show ContDiff ℝ ∞ (c • f) from hf.const_smul c).contDiffOn isOpen_univ _ _ (mem_univ _),
      Mixed.derivs_step _ hf.contDiffOn isOpen_univ _ _ (mem_univ _), ih,
      fderiv_const_smul ((smooth_derivative hf α).differentiable (by simp) _)]
    rfl

/-- Smooth subspace of the bounded Cᵐ fields with its inherited jet norm. -/
def smoothBounded (d m : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ ((SpatialIndex d m × Eucl d) →ᵇ E) where
  carrier := {u | ∃ f : Eucl d → E, ContDiff ℝ ∞ f ∧
    ∀ (α : SpatialIndex d m) (x : Eucl d), u (α,x) = Mixed.derivs axis α.val f x}
  zero_mem' := by
    refine ⟨0, contDiff_const, fun α x => ?_⟩
    have h := partial_smul (f := (0 : Eucl d → E)) contDiff_const 0 α.val
    simp only [zero_smul] at h
    rw [h]
    rfl
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    refine ⟨f+g,hf.add hg,fun α x => ?_⟩
    rw [partial_add hf hg, Pi.add_apply, ← hu, ← hv]
    rfl
  smul_mem' := by
    rintro c u ⟨f,hf,hu⟩
    refine ⟨c • f,hf.const_smul c,fun α x => ?_⟩
    rw [partial_smul hf, Pi.smul_apply, ← hu]
    rfl

namespace smoothBounded

def zeroth (d m : ℕ) : SpatialIndex d m := ⟨0,by simp⟩

/-- The order-zero field determines all the slots. -/
def field (u : smoothBounded d m E) (x : Eucl d) : E := u.val (zeroth d m,x)

theorem represents (u : smoothBounded d m E) :
    ContDiff ℝ ∞ (field u) ∧ ∀ α x, u.val (α,x) = Mixed.derivs axis α.val (field u) x := by
  obtain ⟨f,hf,hu⟩ := u.property
  have he : field u = f := by
    funext x
    rw [field, hu, zeroth, Mixed.derivs_zero]
  rwa [he, and_iff_right hf]

theorem norm_le (u : smoothBounded d m E) {M : ℝ} :
    ‖u‖ ≤ M ↔ ∀ (α : SpatialIndex d m) x, ‖Mixed.derivs axis α.val (field u) x‖ ≤ M := by
  haveI : Nonempty (SpatialIndex d m) := ⟨zeroth d m⟩
  rw [Submodule.coe_norm, BoundedContinuousFunction.norm_le_of_nonempty]
  exact ⟨fun h α x => ((represents u).2 α x) ▸ h (α,x),
    fun h => fun ⟨α,x⟩ => by rw [(represents u).2]; exact h α x⟩

@[simp] theorem field_add (u v : smoothBounded d m E) :
    field (u + v) = field u + field v := rfl

@[simp] theorem field_smul (c : ℝ) (u : smoothBounded d m E) :
    field (c • u) = c • field u := rfl

/-- Each slot is a bounded linear map into the spatial supremum space
used for L² multiplication. -/
def read (α : SpatialIndex d m) : smoothBounded d m E →L[ℝ] (Eucl d →ᵇ E) := by
  let R : smoothBounded d m E →ₗ[ℝ] (Eucl d →ᵇ E) :=
    { toFun := fun u => u.val.compContinuous
        ⟨fun x => (α,x), continuous_const.prodMk continuous_id⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := smoothBounded d m E) (F := Eucl d →ᵇ E) R 1 fun u => ?_
  rw [one_mul]
  exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x =>
    u.val.norm_coe_le_norm (α,x)

theorem read_apply (α : SpatialIndex d m) (u : smoothBounded d m E) (x : Eucl d) :
    read α u x = Mixed.derivs axis α.val (field u) x := (represents u).2 α x

theorem read_zeroth (u : smoothBounded d m E) (x : Eucl d) :
    read (zeroth d m) u x = field u x := rfl

theorem ext {u v : smoothBounded d m E} (h : field u = field v) : u = v := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  rintro ⟨α,x⟩
  rw [(represents u).2, (represents v).2, h]

def ofField (m : ℕ) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ α : SpatialIndex d m, ∃ M : ℝ, ∀ x, ‖Mixed.derivs axis α.val f x‖ ≤ M) :
    smoothBounded d m E := by
  let c (α : SpatialIndex d m) := (hb α).choose
  let M := (Finite.bddAbove_range c).choose
  have he (α : SpatialIndex d m) : c α ≤ M :=
    (Finite.bddAbove_range c).choose_spec (mem_range_self α)
  let u : SpatialIndex d m × Eucl d → E := fun p => Mixed.derivs axis p.1.val f p.2
  have hc : Continuous u := continuous_prod_of_discrete_left.mpr
    fun α => (smooth_derivative hf α.val).continuous
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup u hc M
    (fun p => ((hb p.1).choose_spec p.2).trans (he p.1)),f,hf,fun _ _ => rfl⟩

theorem ofField_apply (m : ℕ) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ α : SpatialIndex d m, ∃ M : ℝ, ∀ x, ‖Mixed.derivs axis α.val f x‖ ≤ M)
    (α : SpatialIndex d m) (x : Eucl d) :
    (ofField m hf hb).val (α,x) = Mixed.derivs axis α.val f x := rfl

@[simp] theorem field_ofField (m : ℕ) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ α : SpatialIndex d m, ∃ M : ℝ, ∀ x, ‖Mixed.derivs axis α.val f x‖ ≤ M) :
    field (ofField m hf hb) = f := by
  funext x
  rw [field, ofField_apply, zeroth, Mixed.derivs_zero]

end smoothBounded

end Curvature.Wave
