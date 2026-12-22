import Curvature.Optical.Bootstrap.Resolvent.Energy.Maps
import Curvature.Optical.Bootstrap.Resolvent.Bulk.Joint
import Curvature.Optical.Massive.Correction.Target

/-!
# The corrected time term in the real summands

For `st:fd112-2:resolvent` the bulk operator is the one supplied by
the correction theorem. Read its input and output derivatives from
the included lists on almost every slice. Project a joint Borel
representative pointwise, so the real fibre condition holds even
on the exceptional set.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Euclidean (energy)
open Massive (Family Ambient Xq)
open Massive.EnergySpace (Data)
open Massive.FaceTraces (Encoding)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk sections sections_ae)
open Sobolev (Gradient)
open Hodge (intervalMeasure)
open Heat.Parameter (Time)
open Fourier.ProductL2 (slice slice_of_ae)
attribute [local instance] InnerProductSpace.complexToReal

variable {s C₀ h η : ℝ} {ι : Type} [Fintype ι] {p q : ι → ℕ}
    {V Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 700000

theorem read_bulk (J : Encoding W p q) {u : Bulk s W} {f : ℝ × X → Ambient p q}
    (hf : MemLp f 2 (slab s)) (he : ∀ᵐ t : Time s ∂intervalMeasure s,
      (fun x => J.incl (slice volume u t x)) =ᵐ[volume] fun x => f (t,x)) :
    ⇑((joint s W).symm u) =ᵐ[slab s] J.read ∘ f := by
  have hm := J.read.comp_memLp' hf
  have hu : joint s W (hm.toLp _) = u := by
    apply (sections s W).injective
    apply Lp.ext
    refine (sections_ae _).trans (EventuallyEq.trans ?_ (sections_ae _).symm)
    filter_upwards [joint_toLp_slice hm,he] with t ht ht'
    rw [ht]
    apply slice_of_ae
    exact ht'.mono fun _ hx => (congrArg J.read hx.symm).trans (J.read_incl _)
  rw [← hu,LinearIsometryEquiv.symm_apply_apply]
  exact hm.coeFn_toLp

def correctionCost (C₀ : ℝ) (J : Encoding W p q) (j : V →L[ℝ] W)
    (π : Gradient 2 W →L[ℝ] Y) (A : ℝ) :=
  max (projectCost C₀ J.extra π) 1 * |A| * insertCost C₀ J j

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] [FiniteDimensional ℂ W]
    [CompleteSpace W] in
theorem correctionCost_nonneg (C₀ : ℝ) (J : Encoding W p q) (j : V →L[ℝ] W)
    (π : Gradient 2 W →L[ℝ] Y) (A : ℝ) : 0 ≤ correctionCost C₀ J j π A := by
  have hi := insertCost_nonneg J C₀ j
  unfold correctionCost
  positivity

private theorem combine {x y z u v : ℝ≥0∞} {A a b : ℝ}
    (hi : x ≤ ENNReal.ofReal a * y) (hc : z + u ≤ ENNReal.ofReal A * x)
    (ho : v ≤ ENNReal.ofReal b * z) :
    v + u ≤ ENNReal.ofReal (max b 1 * |A| * a) * y := by
  have hp : (1:ℝ≥0∞) ≤ ENNReal.ofReal (max b 1) := ENNReal.one_le_ofReal.mpr (le_max_right _ _)
  have hf : 0 ≤ max b 1 := zero_le_one.trans (le_max_right _ _)
  rw [ENNReal.ofReal_mul (mul_nonneg hf (abs_nonneg _)),ENNReal.ofReal_mul hf,
    mul_assoc,mul_assoc]
  refine le_trans (b := ENNReal.ofReal (max b 1) * (z + u)) ?_ ?_
  · rw [mul_add]
    exact add_le_add (ho.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))
      (le_mul_of_one_le_left zero_le hp)
  exact mul_le_mul_right (hc.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self A)) hi)) _

theorem corrected (χ : Cutoff) (F : Family C₀ h η s) (J : Encoding W p q)
    (j : V →L[ℝ] W) (π : Gradient 2 W →L[ℝ] Y)
    (R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)) {A : ℝ}
    (hA : ∀ {f} (e : Data F (J.bundle F) f), Massive.Correction.Solved J χ R e A)
    {Z : ℝ × X → V} {d : Slab s V} (hZ : energy s Z < ⊤) (hd : Hodge.WeakTime s Z d) :
    ∃ (y : ℝ × X → Gradient 2 W) (U err : Slab s (Gradient 2 W)), StronglyMeasurable y ∧
      Hodge.WeakTime s (π ∘ y) (π.compLpL 2 _ U) ∧
      slabR R (j.compLpL 2 _ d) = U + err ∧
      energy s (π ∘ y) + Xq χ .two (restrict s err) ≤
        ENNReal.ofReal (correctionCost C₀ J j π A) * energy s Z := by
  obtain ⟨e,he,_,hi⟩ := insert_energy χ F J j hZ hd
  obtain ⟨_,out,P,U,err,hP,hU,hR,hc⟩ := hA e
  have hp := read_bulk J e.components.derivative_mem hP
  have hu := read_bulk J.extra out.components.derivative_mem hU
  have hinput : (joint s W).symm P = j.compLpL 2 _ d := by
    refine Lp.ext (hp.trans (EventuallyEq.trans ?_ (j.coeFn_compLpL d).symm))
    exact he.mono fun _ hz => (congrArg J.read hz).trans (J.read_incl _)
  obtain ⟨y,hy,hw,_,ho⟩ := project_energy χ F J.extra π out
  refine ⟨y,(joint s _).symm U,(joint s _).symm err,hy,?_,?_,?_⟩
  · refine Sobolev.HasWeakDeriv.congr hw EventuallyEq.rfl ?_
    rw [← Sharp.slab_open]
    exact (hu.symm.fun_comp π).trans (π.coeFn_compLpL _).symm
  · apply (joint s _).injective
    rw [joint_slabR,← hinput,map_add,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,hR]
  · rw [← joint_Xq χ,LinearIsometryEquiv.apply_symm_apply]
    exact combine hi hc ho

end Curvature.Optical.Bootstrap.Resolvent
