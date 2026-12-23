import Curvature.ProductSlab.Atoms.CutWeak
import Curvature.ProductSlab.RadialCap.Result

/-!
# Weak frame derivatives of a continuous graph path on the open slab

For Lemma `st:fd161-2:cap-series`. The frame maps give the weak derivatives `e_iv` and `e_i(e_kv)`
of the position of a graph path on every open cylinder. Tests on the open slab are supported in a
cylinder, so any function which agrees with the classes on all cylinders is the weak derivative on
the whole open slab. In particular the local maps of the atom data of a short datum are the frame
maps of the impulse paths.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open _root_.Curvature.Sobolev (HasWeakDeriv axis)
open Impulse (PathField Slab along along_along along_function cube openCylinder clamp
  ofFunction_ae)
open Restart.Completed (Graph ofFunction)
open Wave (Point)
open Wave.Normal

section Strip

variable {S : ℝ} {f g : Point 3 → ℂ}

/-- The localization of weak derivatives with cylinders of nonnegative size only. -/
theorem weak_strip_nonneg {e : Point 3} (hf : LocallyIntegrableOn f (openStrip 0 S) volume)
    (hg : LocallyIntegrableOn g (openStrip 0 S) volume)
    (h : ∀ L, 0 ≤ L → HasWeakDeriv volume (openCylinder S L) [e] f g) :
    HasWeakDeriv volume (openStrip 0 S) [e] f g := by
  refine ⟨hf,hg,fun φ => ?_⟩
  obtain ⟨L,hL⟩ := exists_cylinder φ.hasCompactSupport (φ.tsupport_subset.trans openStrip_subset)
  have hs : tsupport φ ⊆ openCylinder S (max L 0 + 1) := fun p hp =>
    ⟨(φ.tsupport_subset hp).1,fun i => ((hL hp).2 i).trans_lt
      ((le_max_left L 0).trans_lt (lt_add_one _))⟩
  refine ((h (max L 0 + 1) (by positivity)).equation
    ⟨φ,φ.contDiff,φ.hasCompactSupport,hs⟩).trans ?_
  refine congrArg (((-1 : ℝ) ^ [e].length) • ·) (integral_congr_ae (.of_forall fun x => ?_))
  change Sobolev.testD [e] _ x • f x = Sobolev.testD [e] φ x • f x
  rw [Sobolev.testD_cons,Sobolev.testD_cons]
  rfl

theorem Product.ae_openStrip (P : Product S) {Q : Point 3 → Prop}
    (h : ∀ L, ∀ᵐ p ∂P.volumeOn (Impulse.cylinder S L), Q p) :
    ∀ᵐ p ∂(volume : Measure (Point 3)).restrict (openStrip 0 S), Q p :=
  ae_mono (Measure.restrict_mono_set _ openStrip_subset)
    ((P.ac_volumeOn Subset.rfl).ae_le (P.ae_vol fun n => h n))

end Strip

variable {S Λ : ℝ} (G : Slab S Λ) {η : Ioc (0:ℝ) 1} (z : C(Icc 0 S, Graph η))

/-- The restrictions of a field of the path to cylinders of different size agree. -/
theorem restriction_narrow {L L' : ℝ} (h : L ≤ L') (F : PathField) :
    G.restriction L' F z =ᵐ[G.product.volumeOn (Impulse.cylinder S L)] G.restriction L F z := by
  have hm : G.product.volumeOn (Impulse.cylinder S L) ≤
      G.product.volumeOn (Impulse.cylinder S L') := G.product.volumeOn_mono (cylinder_mono h)
  refine G.ext_slices L ((Lp.aestronglyMeasurable (G.restriction L' F z)).mono_measure hm)
    (Lp.aestronglyMeasurable _) ?_
  filter_upwards [G.restriction_slices L' F z,G.restriction_slices L F z] with t h₁ h₂
  have hc : cube L ⊆ cube L' := fun x hx i => (hx i).trans h
  exact EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hc h₁) h₂.symm

/-- One function on the slab for a field of the path. -/
def pathField (F : PathField) : Point 3 → ℂ := G.product.paste fun L => G.restriction L F z

theorem pathField_ae (F : PathField) (L : ℝ) :
    pathField G z F =ᵐ[G.product.volumeOn (Impulse.cylinder S L)] G.restriction L F z :=
  G.product.paste_ae (T := fun L => G.restriction L F z)
    (fun h => restriction_narrow G z h F) L

theorem pathField_square (F : PathField) (L : ℝ) :
    MemLp (pathField G z F) 2 (G.product.volumeOn (Impulse.cylinder S L)) :=
  (memLp_congr_ae (pathField_ae G z F L)).mpr (Lp.memLp _)

/-- The fields are the weak spatial derivatives on the open slab. -/
theorem pathField_weak (i k : Fin 3) :
    HasWeakDeriv volume (openStrip 0 S) [((0:ℝ),axis i)] (pathField G z .position)
        (pathField G z (.first i)) ∧
      HasWeakDeriv volume (openStrip 0 S) [((0:ℝ),axis i)] (pathField G z (.first k))
        (pathField G z (.second i k)) := by
  have hl (F : PathField) := G.product.locally_integrable (pathField_square G z F)
  have he (F : PathField) (L : ℝ) := G.ae_open (pathField_ae G z F L)
  exact ⟨weak_strip_nonneg (hl _) (hl _) fun L hL =>
      (G.restriction_weak L hL z i k).1.congr (EventuallyEq.symm (he _ L))
        (EventuallyEq.symm (he _ L)),
    weak_strip_nonneg (hl _) (hl _) fun L hL =>
      (G.restriction_weak L hL z i k).2.1.congr (EventuallyEq.symm (he _ L))
        (EventuallyEq.symm (he _ L))⟩

/-- The position of the path as a distribution is given by its field. -/
theorem path_position : stripDist 0 S (graphPosition G.lt.le z) =
    ofFunction volume (openStrip 0 S) (pathField G z .position) := by
  have hu := Impulse.position_curve G.lt.le z
  obtain ⟨f,hf⟩ := hu.joint
  rw [stripDist_eq hf (hu.source.locally hf)]
  refine ofFunction_ae (G.product.ae_openStrip fun L => ?_)
    ((hu.source.locally hf).mono_set openStrip_subset)
  refine EventuallyEq.trans (G.ext_slices L hf.measurable.aestronglyMeasurable
    (Lp.aestronglyMeasurable _) ?_) (pathField_ae G z .position L).symm
  filter_upwards [hf.slices,G.restriction_slices L .position z] with t h₁ h₂
  exact EventuallyEq.trans (ae_restrict_of_ae h₁) h₂.symm

/-- A function which agrees with the frame map on all cylinders is the weak derivative `e_iv`. -/
theorem path_first (i : Fin 3) {v : Point 3 → ℂ}
    (hv : ∀ L, v =ᵐ[G.product.volumeOn (Impulse.cylinder S L)] G.frameMap L (.first i) z) :
    along (G.product.smooth_frame i) (stripDist 0 S (graphPosition G.lt.le z)) =
      ofFunction volume (openStrip 0 S) v := by
  rw [path_position]
  refine (along_function _ fun a => (pathField_weak G z a 0).1).trans (Eq.symm ?_)
  refine ofFunction_ae (G.product.ae_openStrip fun L => ?_) (G.product.locally_integrable fun L =>
    (memLp_congr_ae (hv L)).mpr (Lp.memLp _))
  filter_upwards [hv L,G.first_ae z i,
    ae_all_iff.mpr fun a => pathField_ae G z (.first a) L] with p h₁ h₂ h₃
  rw [h₁,h₂]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (h₃ a).symm

/-- A function which agrees with the frame map on all cylinders is the weak derivative
`e_i(e_kv)`. -/
theorem path_second (i k : Fin 3) {w : Point 3 → ℂ}
    (hw : ∀ L, w =ᵐ[G.product.volumeOn (Impulse.cylinder S L)] G.frameMap L (.second i k) z) :
    along (G.product.smooth_frame i) (along (G.product.smooth_frame k)
      (stripDist 0 S (graphPosition G.lt.le z))) = ofFunction volume (openStrip 0 S) w := by
  rw [path_position,along_function _ fun a => (pathField_weak G z a 0).1]
  refine (along_along _ (G.product.smooth_frame k) (fun a b => (pathField_weak G z a b).2)
    (EventuallyEq.refl _ _)).trans (Eq.symm ?_)
  refine ofFunction_ae ?_ (G.product.locally_integrable fun L =>
    (memLp_congr_ae (hw L)).mpr (Lp.memLp _))
  have h : ∀ᵐ p ∂(volume : Measure (Point 3)).restrict (openStrip 0 S), w p =
      ∑ b, G.frameDeriv i k p b • pathField G z (.first b) p +
        ∑ a, ∑ b, (G.e i p a * G.e k p b) • pathField G z (.second a b) p := by
    refine G.product.ae_openStrip fun L => ?_
    filter_upwards [hw L,G.second_ae z i k,ae_all_iff.mpr fun a => pathField_ae G z (.first a) L,
      ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => pathField_ae G z (.second a b) L]
      with p h₁ h₂ h₃ h₄
    rw [h₁,h₂]
    simp only [h₃,h₄]
  filter_upwards [h,ae_restrict_mem (openStrip 0 S).isOpen.measurableSet] with p hp hm
  rw [hp]
  refine congrArg (· + _) (Finset.sum_congr rfl fun b _ => ?_)
  have hL : p ∈ openCylinder S (‖p.2‖ + 1) := ⟨hm.1,fun j =>
    (PiLp.norm_apply_le p.2 j).trans_lt (lt_add_one _)⟩
  rw [G.frameDeriv_sum i k b hL]
  rfl

end Curvature.ProductSlab.FixedPhase
