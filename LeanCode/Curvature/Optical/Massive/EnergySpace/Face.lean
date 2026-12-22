import Curvature.Optical.Massive.EnergySpace.Face.Rows
import Curvature.Optical.Massive.EnergySpace.Smooth.Bound

/-!
# Smooth lists on a massive face

The two energy bounds use only the slice hypotheses. The comparison
is valid with either or both extended energies infinite.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Euclidean (InEnergy energy)
open Sharp.Frame (Leaf ListSpace Slab)
open Sobolev (L2Class axis Gradient)
open Heat.Parameter (Time)
open FaceTraces.Inputs (grad grad_eq grad_smooth weak_space)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Leaves C₀ h η s E M) (hc : h+η ≤ (2*C₀)⁻¹)
    {r : ℕ} {u : Base → ListSpace r} (hu : ContDiffOn ℝ ∞ u (Strip s))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Face
include hc hu

theorem finite_rows (v : D.EnergyData u) : MemLp (rows D hc u) 2 (slab s) := by
  have hh := v.space_mem.ae_eq (space_unique D hu v)
  exact ⟨measurable D hc hu,(row_size D hc u).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.2)⟩

theorem to_flat (v : D.EnergyData u) : InEnergy s u := by
  have hg := (shift (D.family hc) r).recover v.mem (finite_rows D hc hu v) (weak D hc hu)
  exact (Sharp.Euclidean.inEnergy_iff D.time.1).mpr
    ⟨v.mem,_,_,v.time_mem,hg.mem,v.time_weak,(slice_iff v.mem hg.mem).mp hg⟩

theorem from_flat {d : RealEnergy s (ListSpace r)} (he : d.v =ᵐ[slab s] u) :
    Nonempty (D.EnergyData u) := by
  let A := shift (D.family hc) r
  have hv := d.v_mem.ae_eq he
  have hg := d.sliceGradient.congr he EventuallyEq.rfl
  obtain ⟨hm,hw,_⟩ := A.forward hv hg
  have heq : A.covariant u d.dx =ᵐ[slab s] rows D hc u := by
    have hh (i : Fin 2) := (hw i).unique (weak D hc hu i)
    simp_rw [← Sharp.slab_open] at hh
    filter_upwards [ae_all_iff.mpr hh] with z hz
    have ha : A.covariant u d.dx z + A.apply u z =
        rows D hc u z + A.apply u z := PiLp.ext (fun i => hz i)
    exact add_right_cancel ha
  have hdx : MemLp (grad D.toSetting u) 2 (slab s) := by
    refine ⟨?_,(row_size D hc u).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.ae_eq heq).2)⟩
    rw [Sharp.slab_closed]
    exact (grad_smooth D.toSetting hu).continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  exact ⟨⟨d.dt,grad D.toSetting u,hv,d.dt_mem,hdx,
    d.time_weak.congr (by rw [← Sharp.slab_open]; exact he) EventuallyEq.rfl,
    weak_space D.toSetting hu⟩⟩

theorem domain : Nonempty (D.EnergyData u) ↔ InEnergy s u := by
  constructor
  · rintro ⟨v⟩
    exact to_flat D hc hu v
  rintro ⟨d,hd⟩
  exact from_flat D hc hu hd.symm

theorem sizes (v : D.EnergyData u) {d : RealEnergy s (ListSpace r)} (he : d.v =ᵐ[slab s] u) :
    d.size ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * v.size ∧
    v.size ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * d.size := by
  have ht : d.dt =ᵐ[slab s] v.dt := by
    rw [Sharp.slab_open] at he ⊢
    exact d.time_weak.eq_of_source v.time_weak he
  have hv := ((timeValue d).congr he).unique v.timeValue D.time.1 D.initial
  obtain ⟨h₁,h₂⟩ := bulk_transfer (shift (D.family hc) r) (finite_rows D hc hu v) (weak D hc hu) he
  obtain ⟨h₃,h₄⟩ := row_size D hc u
  have hb : v.bulk = eLpNorm v.dt 2 (slab s) +
      eLpNorm (grad D.toSetting u) 2 (slab s) + eLpNorm u 2 (slab s) := by
    rw [Hodge.Setting.EnergyData.bulk,eLpNorm_congr_ae (space_unique D hu v)]
    exact (show ∀ a b c : ℝ≥0∞, a+b+c = c+b+a by intros; ac_rfl) _ _ _
  rw [Sharp.RealEnergy.size,Hodge.Setting.EnergyData.size,hb,
    eLpNorm_congr_ae ht,eLpNorm_congr_ae he,hv]
  exact Smooth.bounds h₁ h₂ h₃ h₄ (cap_bounds D hc (v.value 0)).1 (cap_bounds D hc (v.value 0)).2

end Face

include hc hu in
theorem smooth_leaves :
    energy s u ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * D.energy u ∧
    D.energy u ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * energy s u := by
  by_cases hn : Nonempty (D.EnergyData u)
  · obtain ⟨v⟩ := hn
    obtain ⟨d,hd⟩ := Face.to_flat D hc hu v
    rw [Sharp.Euclidean.energy_of_ae hd,(D.sizes v).2]
    exact Face.sizes D hc hu v hd.symm
  rw [Hodge.Setting.energy,dif_neg hn,Sharp.Euclidean.energy_outside (mt (Face.domain D hc hu).mpr hn),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (smoothCost_pos (4*C₀) r)).ne']
  exact ⟨le_rfl,le_rfl⟩

theorem face (F : Massive.Face C₀ h η s E M) (hs : h+η ≤ (2*C₀)⁻¹)
    (hu : ContDiffOn ℝ ∞ u (Strip s)) :
    energy s u ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * F.energy u ∧
    F.energy u ≤ ENNReal.ofReal (smoothCost (4*C₀) r) * energy s u :=
  smooth_leaves (Leaves.ofFace F) hs hu

end Curvature.Optical.Massive.EnergySpace
