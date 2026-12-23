import Curvature.ProductSlab.Atoms.CutAtoms
import Curvature.ProductSlab.Atoms.Weak

/-!
# Weak derivatives across the births

Part of Lemma `st:fd163-1:completed`. On each time slice the mask of a birth is a scalar constant
and commutes with the spatial test identities. Integration in time gives the weak derivatives of a
finite list of cut core atoms on the open slab, also across the births, whose slices are null.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open _root_.Curvature.Sobolev (HasWeakDeriv axis hasWeakDeriv_of_contDiffOn testD testD_cons
  testD_nil)
open Impulse (along along_function openCylinder)
open Restart.Completed (apply_eq_sum ofFunction)
open Wave (Point)
open Wave.Normal

section Strip

variable {S : ℝ} {f g : Point 3 → ℂ}

theorem locally_cylinder (h : ∀ L, MemLp f 2 (volume.restrict (Impulse.cylinder S L))) :
    LocallyIntegrableOn f (openStrip 0 S) volume := by
  refine (locallyIntegrableOn_iff (openStrip 0 S).isOpen.isLocallyClosed).mpr fun B hB hc => ?_
  obtain ⟨L,hL⟩ := exists_cylinder hc (hB.trans openStrip_subset)
  exact IntegrableOn.mono_set ((h L).integrable one_le_two) hL

/-- A weak derivative on all open cylinders is one on the open slab, since tests are compact. -/
theorem weak_strip {e : Point 3} (hf : LocallyIntegrableOn f (openStrip 0 S) volume)
    (hg : LocallyIntegrableOn g (openStrip 0 S) volume)
    (h : ∀ L, HasWeakDeriv volume (openCylinder S L) [e] f g) :
    HasWeakDeriv volume (openStrip 0 S) [e] f g := by
  refine ⟨hf,hg,fun φ => ?_⟩
  obtain ⟨L,hL⟩ := exists_cylinder φ.hasCompactSupport (φ.tsupport_subset.trans openStrip_subset)
  have hs : tsupport φ ⊆ openCylinder S (L + 1) := fun p hp =>
    ⟨(φ.tsupport_subset hp).1,fun i => ((hL hp).2 i).trans_lt (lt_add_one L)⟩
  refine ((h (L + 1)).equation ⟨φ,φ.contDiff,φ.hasCompactSupport,hs⟩).trans ?_
  refine congrArg (((-1 : ℝ) ^ [e].length) • ·) (integral_congr_ae (.of_forall fun x => ?_))
  change testD [e] _ x • f x = testD [e] φ x • f x
  rw [testD_cons,testD_cons]
  rfl

variable {v : Point 3 → ℂ} {c : ℝ → ℝ} (hc : Measurable c) {M : ℝ} (hM : ∀ t, |c t| ≤ M)
include hc hM

theorem cut_memLp (hv : ContinuousOn v (strip 0 S)) (L : ℝ) :
    MemLp (fun p : Point 3 => c p.1 • v p) 2 (volume.restrict (Impulse.cylinder S L)) := by
  have hv' := hv.mono (cylinder_strip L)
  obtain ⟨C,hC⟩ := (Impulse.cylinder_compact S L).exists_bound_of_continuousOn hv'
  refine MemLp.of_bound ((hc.comp measurable_fst).aestronglyMeasurable.smul
    (hv'.aestronglyMeasurable (Impulse.cylinder_measurable S L))) (M * C)
      (ae_restrict_of_forall_mem (Impulse.cylinder_measurable S L) fun p hp => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hM _) (hC p hp) (norm_nonneg _) ((abs_nonneg _).trans (hM p.1))

/-- A bounded coefficient of the time commutes with the weak spatial derivatives. -/
theorem cut_weak (hv : ContDiffOn ℝ ∞ v (strip 0 S)) (a : Fin 3) :
    HasWeakDeriv volume (openStrip 0 S) [((0:ℝ),axis a)] (fun p => c p.1 • v p)
      fun p => c p.1 • fderiv ℝ (fun y => v (p.1,y)) p.2 (axis a) := by
  have hd : ContinuousOn (fun p : Point 3 => fderiv ℝ (fun y => v (p.1,y)) p.2 (axis a))
      (strip 0 S) := (spatial_smooth hv).continuousOn.clm_apply continuousOn_const
  let V (t : ℝ) : Space → ℂ := if t ∈ Icc 0 S then fun x => v (t,x) else 0
  have hV (t : ℝ) : ContDiff ℝ ∞ (V t) := by
    by_cases ht : t ∈ Icc 0 S
    · simp only [V,if_pos ht]
      exact slice_smooth hv ht
    · simp only [V,if_neg ht]
      exact contDiff_const
  have he {t : ℝ} (ht : t ∈ Icc 0 S) : V t = fun x => v (t,x) := if_pos ht
  refine weak_strip (locally_cylinder (cut_memLp hc hM hv.continuousOn))
    (locally_cylinder (cut_memLp hc hM hd)) fun L => ?_
  refine Impulse.cylinder_weak (vs := [axis a]) (f := fun t x => c t • V t x)
    (g := fun t x => c t • fderiv ℝ (V t) x (axis a)) (cut_memLp hc hM hv.continuousOn L)
    (cut_memLp hc hM hd L) ?_ ?_ fun t => ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact .of_forall fun x => by simp only [he ht]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact .of_forall fun x => by simp only [he ht]
  · refine (hasWeakDeriv_of_contDiffOn (((hV t).const_smul (c t)).contDiffOn.of_le (by simp))
      (axis a)).congr EventuallyEq.rfl (.of_forall fun x => ?_)
    change fderiv ℝ (fun y => c t • V t y) x (axis a) = _
    rw [fderiv_fun_const_smul ((hV t).differentiable (by simp) x)]
    rfl

end Strip

variable {S : ℝ} {P : Product S} {α : Type*} {A : Finset α} {c : α → ℝ → ℝ} {w : α → ℝ}
    {F : α → Point 3 → ℂ}

/-- The weak frame derivatives act on the functions of a finite combination only. -/
theorem Product.along_combination (hF : ∀ a, ContDiffOn ℝ ∞ (F a) (strip 0 S))
    (hc : ∀ a, Measurable (c a)) (hw : ∀ a t, |c a t| ≤ w a) (i : Fin 3) :
    along (P.smooth_frame i) (ofFunction volume (openStrip 0 S) (combination A c F)) =
      ofFunction volume (openStrip 0 S) (combination A c fun a => P.d i (F a)) := by
  refine (along_function _ fun b => HasWeakDeriv.finset_sum A fun a _ =>
    cut_weak (hc a) (hw a) (hF a) b).trans (congrArg _ (funext fun p => ?_))
  simp only [combination,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Product.d,apply_eq_sum _ (P.e i p),Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem combination_locally (hF : ∀ a, ContDiffOn ℝ ∞ (F a) (strip 0 S))
    (hc : ∀ a, Measurable (c a)) (hw : ∀ a t, |c a t| ≤ w a) :
    LocallyIntegrableOn (combination A c F) (openStrip 0 S) volume :=
  locally_cylinder fun L => memLp_finsetSum A fun a _ =>
    cut_memLp (hc a) (hw a) (hF a).continuousOn L

variable {K : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [SeparableSpace X] {D : AtomData P K X} {ι : Type*} (U : CutAtoms D ι)

theorem CutAtoms.coefficient_measurable (i : ι) : Measurable (U.coefficient i) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The leaf derivatives `e_iU` and `e_ie_kU` of a finite list are its weak derivatives on the open
slab, also across the births. -/
theorem CutAtoms.weak [Fintype ι] (i k : Fin 3) :
    along (P.smooth_frame i) (ofFunction volume (openStrip 0 S) U.field) =
        ofFunction volume (openStrip 0 S) (P.d i U.field) ∧
      along (P.smooth_frame i) (along (P.smooth_frame k)
        (ofFunction volume (openStrip 0 S) U.field)) =
        ofFunction volume (openStrip 0 S) (P.d i (P.d k U.field)) := by
  have h₀ (a) := P.atom_smooth (U.rep_smooth a) D.R
  have h₁ (i) := Product.along_combination (P := P) (A := Finset.univ) h₀ U.coefficient_measurable
    U.coefficient_le i
  have h₂ := Product.along_combination (P := P) (A := Finset.univ) (fun a => P.d_smooth (h₀ a) k)
    U.coefficient_measurable U.coefficient_le i
  constructor
  · refine (h₁ i).trans (ofFunction_congr (fun p hp => ?_) (combination_locally
      (fun a => P.d_smooth (h₀ a) i) U.coefficient_measurable U.coefficient_le))
    exact ((U.deriv_field (openStrip_subset hp) i k).1).symm
  · refine (congrArg (along (P.smooth_frame i)) (h₁ k)).trans (h₂.trans (ofFunction_congr
      (fun p hp => ?_) (combination_locally (fun a => P.d_smooth (P.d_smooth (h₀ a) k) i)
        U.coefficient_measurable U.coefficient_le)))
    exact ((U.deriv_field (openStrip_subset hp) i k).2).symm

end Curvature.ProductSlab.FixedPhase
