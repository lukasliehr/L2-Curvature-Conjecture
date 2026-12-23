import Curvature.LowReference.CrossingCoefficients
import Curvature.Optical.Lapse.Potential.Temporal
import Curvature.ProductSlab.Representatives

/-!
# Continuous paths of the potential in the normal labels

For `st:a20-reference-potential:low`. The word estimates apply to the supplied potential, since it
is the unique solution on each leaf. The first derivatives in the labels are continuous in `H¹`.
The equation `□B = -T²B - curl A + ∑ a_j e_j B` puts `□B` in the class `𝒩`, hence `TB` and `□B`
are continuous in the scalar energy space `E` with its sum norm. The array `dA` is bounded on the
closed slab. None of these bounds enters a quantitative constant.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open scoped Sobolev.Homogeneous
open Bel (ChartPoint)
open Connection (sign)
open Connection.Buffer (Cb)
open Coulomb.Window (SobolevPath)
open Framed (len)
open Harmonic (X)
open LowReference (ClassB ClassC ClassH ClassN arrayField normalized_jets path_smooth
  sobolevPath_orders spaceGradient)
open Sobolev (ScalarEnergy classicalGradient)

variable {S : ℝ} {f : ChartPoint → ℝ}

/-- The slices of `f` with their classical gradients form a continuous path on `[0,S]` in the scalar
energy space `E` of `st:fm154-1:energy`, for its sum norm. -/
def EnergyCurve (S : ℝ) (f : ChartPoint → ℝ) : Prop :=
  ∃ u : ℝ → ScalarEnergy, ContinuousOn u (Icc 0 S) ∧ ∀ t ∈ Icc 0 S,
    ScalarEnergy.value (u t) =ᵐ[volume] (fun x : X => f (t,x)) ∧
      ScalarEnergy.gradient (u t) =ᵐ[volume] classicalGradient fun x : X => f (t,x)

theorem energy_curve (hS : 0 < S) (hf : ClassN 0 S f) : EnergyCurve S f := by
  obtain ⟨u, hu, he⟩ := (normalized_jets hS hf.bounded.smooth hf.six hf.gradient.path).2.1
  refine ⟨fun t => ProductSlab.energyL (u t), ProductSlab.energyL.continuous.comp_continuousOn
    ((path_smooth hS).mp hu).continuousOn, fun t ht => ?_⟩
  have h := he 0 t ht
  rw [iteratedDerivWithin_zero] at h
  change ⇑(ScalarEnergy.value (ProductSlab.energy (u t))) =ᵐ[volume] _ ∧ _
  rw [ProductSlab.energy_value]
  exact h

/-- A field of the class `𝒞` is bounded on the closed slab. -/
theorem class_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ChartPoint → V}
    (hS : 0 < S) (hf : ClassC 0 S f) : ∃ K : ℝ, ∀ z ∈ slab S, ‖f z‖ ≤ K := by
  obtain ⟨F, hF, he⟩ := hf.path 0
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((path_smooth hS).mp hF).continuousOn
  refine ⟨K, fun z hz => ?_⟩
  rw [show f z = Cb.field (F z.1) z.2 from (congrFun (he z.1 hz.1) z.2).symm]
  exact (Cb.norm_le _ _).trans (hK z.1 hz.1)

namespace PotentialData

variable {P : PotentialParameters} {m : ℝ} (D : PotentialData P S m) (i : Fin 3) (α β : Fin 4)

theorem gradient_path :
    SobolevPath 0 S 0 1 fun t x => spaceGradient (fun z => D.B i z α β) (t,x) :=
  (sobolevPath_orders D.length).mp ((D.potential_class i α β).gradient.path 1) 0

theorem time_curve : EnergyCurve S (D.dT fun z => D.B i z α β) :=
  energy_curve D.length (D.rate_class (D.potential_class i α β))

theorem frame_class (hf : ClassB 0 S f) : ClassH 0 S (D.ds f i) := D.jet.space_letter hf i

theorem conn_class : ClassH 0 S (D.conn i.succ α β) :=
  ClassH.mul (ClassC.const (sign α)) (D.jet.connection_entry i α β)

theorem lowered_class : ClassH 0 S fun z => D.loweredCurl i z α β :=
  ClassH.sum Finset.univ fun j _ => ClassH.sum Finset.univ fun l _ =>
    ClassH.mul (ClassC.const (WeylArray.epsilon i j l))
      (D.frame_class j ((D.conn_class l α β).toN D.length).toClassB)

/-- The wave operator of an entry is `-T²B - curl A + ∑ a_j e_j B` on the closed slab. -/
theorem box_entry {z : ChartPoint} (hz : z ∈ slab S) : D.box (fun z => D.B i z α β) z =
    -D.dT (D.dT fun z => D.B i z α β) z +
      (-D.loweredCurl i z α β + ∑ j, D.aa j z * D.ds (fun z => D.B i z α β) j z) := by
  have h := D.pointwise hz.1 z.2 i α β
  rw [Framed.box, Framed.spatialWave, ← h, neg_neg, D.lap_leaf (D.smooth_B i α β) hz.1]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  rw [show D.a j z = D.aa j z from D.log_lapse hz j]

theorem box_class : ClassN 0 S (D.box fun z => D.B i z α β) := by
  have h := D.potential_class i α β
  have hT := D.rate_class (D.rate_class h)
  have hs : ClassH 0 S fun z => ∑ j, D.aa j z * D.ds (fun z => D.B i z α β) j z :=
    ClassH.sum Finset.univ fun j _ =>
      ClassH.mul (D.jet.acceleration_entry j).toC (D.frame_class j h.toClassB)
  exact (hT.neg.add (((D.lowered_class i α β).neg.add hs).toN D.length)).congr
    fun z hz => D.box_entry i α β hz

theorem wave_curve : EnergyCurve S (D.box fun z => D.B i z α β) :=
  energy_curve D.length (D.box_class i α β)

omit i α β in
/-- The array `dA` has a finite supremum on the closed slab. -/
theorem derivative_bounded : ∃ K : ℝ, ∀ z ∈ slab S, len (D.d D.pairs) z ≤ K := by
  have h : ClassH 0 S (arrayField (D.d D.pairs)) := ClassH.array_iff.mpr fun a =>
    D.frame_class a.1 ((D.conn_class a.2.1 a.2.2.val.1 a.2.2.val.2).toN D.length).toClassB
  obtain ⟨K, hK⟩ := class_bounded D.length h.toC
  exact ⟨K, fun z hz => Framed.arrayField_norm (U := D.d D.pairs) z ▸ hK z hz⟩

end PotentialData
end Curvature.Optical.Lapse
