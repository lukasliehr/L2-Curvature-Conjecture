import Curvature.Coulomb.Initial.TemporalBound.Absorption
import Curvature.Elliptic.ScalarChart.InitialLapse

/-!
# Initial temporal estimates by the Coulomb equation

Lemma `st:fd038-2:initial-connection`. On the initial leaf of a vacuum normal chart with a smooth
Coulomb frame the lapse lemma bounds the lapse and the acceleration. The Coulomb equation for `A₀`
and the absorption of `‖A₀‖₆ + ‖DA₀‖₂` bound the temporal connection by the size s of the data.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Connection
open Connection.Temporal (VacuumChart SlabFrame mul_ofReal add_ofReal leaf_smooth slab_chart
  entriesL chartCost chartCost_pos)
open Connection.Temporal.ChartEnergy (chart_energy)
open Connection.Temporal.VacuumChart (setting)
open Elliptic.ReferenceChart (Pair leafNorm)
open Elliptic.ScalarChart (Metric)
open Elliptic.ScalarChart.InitialLapse (initial_lapse)
open Elliptic.ScalarChart.Inverse (Small C₀ C₀_pos)
open Optical
open Optical.NormalData (Event)
open Sobolev (classicalGradient)
open TemporalBound

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The initial time of the chart. -/
def startTime (V : VacuumChart) : V.J := ⟨0,left_mem_Icc.mpr V.pos.le⟩

section Statement

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E)

/-- The size `‖Dg‖₃ + ‖k‖₂ + ‖k‖₆ + ‖𝐑‖_{2,g} + ‖De‖₃ + sup_{2≤p≤6} ‖A‖_p + ‖dA‖₂` of the data on
the initial leaf. The curvature is measured with the leaf volume. -/
def initialInput : ℝ≥0∞ :=
  eLpNorm (classicalGradient (leafGram V.space 0)) 3 volume +
  eLpNorm (leafSecond V.space 0) 2 volume +
  eLpNorm (leafSecond V.space 0) 6 volume +
  leafNorm (leafGram V.space 0) 2 (fun x : X => curvEntries (setting h) (startTime V,x)) +
  eLpNorm (classicalGradient (frameMatrix E 0)) 3 volume +
  (⨆ p ∈ Icc (2:ℝ≥0∞) 6,
    eLpNorm (fun x : X => (setting h).spatialEntries (startTime V,x)) p volume) +
  eLpNorm (fun x : X => (setting h).derivArray (setting h).spatialEntries (startTime V,x)) 2 volume

/-- The sum `‖Dn‖₃ + ‖A₀‖₆ + ‖DA₀‖₂ + ‖dA₀‖₂ + ‖TA‖₂ + ‖A₀‖₄ + ‖dA₀‖₃ + ‖ddA₀‖_{3/2}` on the
initial leaf. -/
def temporalOutput : ℝ≥0∞ :=
  eLpNorm (classicalGradient fun x : X => V.space.n (0,x)) 3 volume +
  eLpNorm (fun x : X => (setting h).temporalEntries (startTime V,x)) 6 volume +
  eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (startTime V,x)) 2 volume +
  eLpNorm (fun x : X => (setting h).derivArray (setting h).temporalEntries (startTime V,x)) 2
    volume +
  eLpNorm (fun x : X => (setting h).timeArray (setting h).spatialEntries (startTime V,x)) 2
    volume +
  eLpNorm (fun x : X => (setting h).temporalEntries (startTime V,x)) 4 volume +
  eLpNorm (fun x : X => (setting h).derivArray (setting h).temporalEntries (startTime V,x)) 3
    volume +
  eLpNorm (fun x : X => (setting h).derivArray ((setting h).derivArray
    (setting h).temporalEntries) (startTime V,x)) (3/2) volume

end Statement

namespace TemporalBound

/-- The constant of the two energy bounds. -/
def energyConst : ℝ := chart_energy.choose

theorem energyConst_pos : 0 < energyConst := chart_energy.choose_spec.1

variable {V : VacuumChart} {E : Fin 3 → Event → X} {h : SlabFrame V.space E} {r : V.J} {K s m : ℝ}
  (B : LeafBounds h r K s) (hm : 0 ≤ m)
  (h₆ : eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) 6 volume ≤ ENNReal.ofReal m)
  (h₂ : eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) 2 volume ≤
    ENNReal.ofReal m)

theorem sourceCost_pos (hK : 1 ≤ K) : 0 < sourceCost K := by
  unfold sourceCost
  positivity

include B hm h₆ h₂ in
/-- The estimates for one entry of `A₀`. -/
theorem LeafBounds.entry (k : Unit × Pair) :
    eLpNorm (leafEntry h r k) 6 volume ≤
      ENNReal.ofReal (energyConst * (sourceCost K * (s * (s + m)))) ∧
    eLpNorm (classicalGradient (leafEntry h r k)) 2 volume ≤
      ENNReal.ofReal (energyConst * (sourceCost K * (s * (s + m)))) ∧
    eLpNorm (leafEntry h r k) 4 volume ≤
      ENNReal.ofReal (energyConst * (sourceCost K * (s * (s + m)))) ∧
    eLpNorm (classicalGradient (leafEntry h r k)) 3 volume ≤
      ENNReal.ofReal (C₀ * (sourceCost K * (s * (s + m)))) ∧
    eLpNorm (classicalGradient (classicalGradient (leafEntry h r k))) (3/2) volume ≤
      ENNReal.ofReal (C₀ * (sourceCost K * (s * (s + m)))) := by
  have hu := leafEntry_smooth h r k
  have hw := leafEntry_weak h r B.metric k
  have u₆ : MemLp (leafEntry h r k) 6 volume := ⟨hu.continuous.aestronglyMeasurable,
    ((eLpNorm_mono fun x => PiLp.norm_apply_le ((setting h).temporalEntries (r,x)) k).trans
      h₆).trans_lt ENNReal.ofReal_lt_top⟩
  have u₂ : MemLp (classicalGradient (leafEntry h r k)) 2 volume :=
    ⟨(entry_gradient h r k).aestronglyMeasurable,
      ((eLpNorm_mono fun x => (gradient_parts h r x).1 k).trans h₂).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨m₁,f₁⟩ := B.source_size hm h₆ h₂ k (.inl rfl)
  obtain ⟨m₂,f₂⟩ := B.source_size hm h₆ h₂ k (.inr (.inl rfl))
  obtain ⟨m₃,f₃⟩ := B.source_size hm h₆ h₂ k (.inr (.inr rfl))
  obtain ⟨e₁,e₂⟩ := chart_energy.choose_spec.2 (V.gram r) (leafEntry h r k) _ B.metric hu u₆ u₂
    hw m₁
  have e₃ := Elliptic.ScalarChart.Inverse.estimate B.metric B.small hu u₆ u₂ (.inl ⟨rfl,rfl⟩) m₃ hw
  have hE := energyConst_pos.le
  have b₁ := e₁.trans (mul_ofReal hE le_rfl f₁)
  have b₃ := e₃.trans (mul_ofReal C₀_pos.le le_rfl f₃)
  exact ⟨le_self_add.trans b₁,le_add_self.trans b₁,(e₂ m₂).trans (mul_ofReal hE le_rfl f₂),
    le_add_self.trans b₃,le_self_add.trans b₃⟩

/-- The final constant for data of size `K s`. -/
def outputCost (K : ℝ) : ℝ := K + 14 + 1296 * K ^ 2 + 12 * (energyConst * sourceCost K) +
  24 * (C₀ * sourceCost K) + 24 * (1 + K) * (C₀ * sourceCost K)

include B in
/-- Absorption, `M ≤ C s (s + M)` implies `M ≤ s` for small s, and the remaining norms. -/
theorem LeafBounds.output (m₆ : MemLp (fun x : X => (setting h).temporalEntries (r,x)) 6 volume)
    (m₂ : MemLp (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) 2 volume)
    (hs : 24 * (energyConst * sourceCost K) * s ≤ 1) :
    eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) 6 volume +
      eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) 2 volume +
      eLpNorm (fun x : X => (setting h).derivArray (setting h).temporalEntries (r,x)) 2 volume +
      eLpNorm (fun x : X => (setting h).timeArray (setting h).spatialEntries (r,x)) 2 volume +
      eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) 4 volume +
      eLpNorm (fun x : X => (setting h).derivArray (setting h).temporalEntries (r,x)) 3 volume +
      eLpNorm (fun x : X => (setting h).derivArray ((setting h).derivArray
        (setting h).temporalEntries) (r,x)) (3/2) volume ≤
      ENNReal.ofReal ((outputCost K - K) * s) := by
  have hK : 0 ≤ K := zero_le_one.trans B.one_le
  have h₀ := B.nonneg
  have hE := energyConst_pos
  have hC := C₀_pos
  have hL := sourceCost_pos B.one_le
  set L := sourceCost K
  set M := eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) 6 volume +
    eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) 2 volume with hM
  have hf : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨m₆.2.ne,m₂.2.ne⟩
  set m := M.toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have he : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hf).symm
  have h₆ : eLpNorm (fun x : X => (setting h).temporalEntries (r,x)) 6 volume ≤
      ENNReal.ofReal m := he ▸ le_self_add
  have h₂ : eLpNorm (classicalGradient fun x : X => (setting h).temporalEntries (r,x)) 2 volume ≤
      ENNReal.ofReal m := he ▸ le_add_self
  have key := B.entry hm h₆ h₂
  have hms : m ≤ s := by
    have b₁ := value_bound h r (p := 6) (by norm_num) fun k => (key k).1
    have b₂ := gradient_bound h r one_le_two fun k => (key k).2.1
    have hb := add_ofReal (by positivity) (by positivity) b₁ b₂
    rw [← hM,he] at hb
    have hb' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
    have hq : 24 * (energyConst * L) * s * (s + m) ≤ 1 * (s + m) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    nlinarith
  have hq : s * (s + m) ≤ 2 * s := by nlinarith [B.le_one]
  have hq₁ : energyConst * (L * (s * (s + m))) ≤ energyConst * L * (2 * s) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hq₂ : C₀ * (L * (s * (s + m))) ≤ C₀ * L * (2 * s) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have v₁ : M ≤ ENNReal.ofReal (2 * s) := he ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have v₂ := (B.frame_size h₂).trans (ENNReal.ofReal_le_ofReal
    (show 12 * m ≤ 12 * s by linarith))
  have v₃ := (B.rate_size hm h₆ h₂).trans (ENNReal.ofReal_le_ofReal
    (show 648 * K ^ 2 * (s + m) ≤ 1296 * K ^ 2 * s by nlinarith [sq_nonneg K]))
  have v₄ := value_bound h r (p := 4) (by norm_num) fun k =>
    (key k).2.2.1.trans (ENNReal.ofReal_le_ofReal hq₁)
  have g₃ (k) := (key k).2.2.2.1.trans (ENNReal.ofReal_le_ofReal hq₂)
  have g₂ (k) := (key k).2.2.2.2.trans (ENNReal.ofReal_le_ofReal hq₂)
  have v₅ := first_bound h r B.metric (p := 3) (by norm_num) g₃
  have v₆ := (second_bound h r B.metric (by positivity) (mul_nonneg hK h₀) B.frame g₃ g₂).trans
    (ENNReal.ofReal_le_ofReal (show 12 * (C₀ * L * (2 * s) + K * s * (C₀ * L * (2 * s))) ≤
      24 * (1 + K) * (C₀ * L) * s by
        have : s * (K * (C₀ * L * s)) ≤ 1 * (K * (C₀ * L * s)) :=
          mul_le_mul_of_nonneg_right B.le_one (by positivity)
        nlinarith))
  refine (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity) (by positivity)
    (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity) (by positivity)
      (add_ofReal (by positivity) (by positivity) v₁ v₂) v₃) v₄) v₅) v₆).trans_eq
        (congrArg ENNReal.ofReal ?_)
  unfold outputCost
  ring

end TemporalBound

/-- **Lemma `st:fd038-2:initial-connection`.** The constants depend on nothing. The frame is a
smooth adapted Coulomb frame on the closed slab, the lapse tends to one on the initial leaf, and
`κ_*` is the threshold of the small chart lemma. -/
theorem initial_connection : ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
    ∀ (V : VacuumChart) (E : Fin 3 → Event → X) (h : SlabFrame V.space E),
      (setting h).Coulomb →
      Tendsto (fun x : X => V.space.n (0,x)) (cocompact X) (𝓝 1) →
      Metric (leafGram V.space 0) → Small (leafGram V.space 0) →
      MemLp (fun x : X => (setting h).temporalEntries (startTime V,x)) 6 volume →
      MemLp (classicalGradient fun x : X => (setting h).temporalEntries (startTime V,x)) 2
        volume →
      ∀ s ∈ Icc 0 δ, initialInput h ≤ ENNReal.ofReal s →
        (∀ x : X, 1/2 ≤ V.space.n (0,x)) ∧ temporalOutput h ≤ ENNReal.ofReal (C * s) := by
  obtain ⟨Cₙ,δₙ,hCₙ,hδₙ,hl⟩ := initial_lapse
  have hg₀ := chartCost_pos
  set K := Cₙ + chartCost with hKdef
  have hK : 1 ≤ K := by linarith
  have hE := energyConst_pos
  have hC := C₀_pos
  have hL := sourceCost_pos hK
  have hcost : 0 < 24 * (energyConst * sourceCost K) := by positivity
  refine ⟨outputCost K,min 1 (min δₙ (24 * (energyConst * sourceCost K))⁻¹),?_,by positivity,
    fun V E h hc hn hg hsm m₆ m₂ s hs hi => ?_⟩
  · have : 0 ≤ 1296 * K ^ 2 + 12 * (energyConst * sourceCost K) + 24 * (C₀ * sourceCost K) +
      24 * (1 + K) * (C₀ * sourceCost K) := by positivity
    unfold outputCost
    linarith
  obtain ⟨h₀,hle⟩ := hs
  have h₁ : s ≤ 1 := hle.trans (min_le_left _ _)
  have hδ : s ≤ δₙ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq : 24 * (energyConst * sourceCost K) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hcost.le
    rwa [mul_inv_cancel₀ hcost.ne'] at h
  let r := startTime V
  have hks : s ≤ K * s := le_mul_of_one_le_left h₀ hK
  have hns : Cₙ * s ^ 2 ≤ K * s := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  -- the seven terms of the input
  have i₇ := (le_add_self).trans hi
  have hi₆ := (le_self_add).trans hi
  have i₆ := (le_add_self).trans hi₆
  have hi₅ := (le_self_add).trans hi₆
  have i₅ := (le_add_self).trans hi₅
  have hi₄ := (le_self_add).trans hi₅
  have i₄ := (le_add_self).trans hi₄
  have hi₃ := (le_self_add).trans hi₄
  have hk : ContDiff ℝ ∞ (leafSecond V.space 0) :=
    entriesL.contDiff.comp (leaf_shape_smooth (P := V.space) (w := ((0:ℝ),(0:X)))
      (V.mem r.property 0))
  have hn' : ContDiff ℝ ∞ fun y : X => V.space.n (0,y) :=
    leaf_smooth (slab_chart.mp V.space.smooth_n) fun y => V.mem r.property y
  obtain ⟨hh,hb⟩ := hl (leafGram V.space 0) (leafSecond V.space 0) (fun y : X => V.space.n (0,y)) s
    hg hsm hk hn' (fun x => lapse_laplacian (V := V) (r := r) x hg) hn ⟨h₀,hδ⟩ hi₃
  have hb := hb (frameMatrix E 0) (frame_smooth h r) (frame_orthonormal h r)
  have hacc := (le_add_self).trans hb
  have hDn : eLpNorm (classicalGradient fun x : X => V.space.n (0,x)) 3 volume ≤
      ENNReal.ofReal (K * s) :=
    ((le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))).trans hb).trans
      (ENNReal.ofReal_le_ofReal hns)
  have hcurv := (((Elliptic.ScalarChart.comparison.{0}).choose_spec.2 _ hg).arrays _
    (fun x : X => curvEntries (setting h) (r,x)) 2 one_le_two).2.1
  have B : LeafBounds h r K s :=
    { metric := hg
      small := hsm
      coulomb := hc
      one_le := hK
      nonneg := h₀
      le_one := h₁
      space := fun p hp => ((le_iSup₂ (f := fun (p : ℝ≥0∞) (_ : p ∈ Icc (2:ℝ≥0∞) 6) =>
        eLpNorm (fun x : X => (setting h).spatialEntries (startTime V,x)) p volume) p hp).trans
          i₆).trans (ENNReal.ofReal_le_ofReal hks)
      accel := fun p hp => by
        rw [show (fun x : X => accelEntries (setting h) (r,x)) = _ from funext (accel_leaf h r)]
        exact ((le_iSup₂ (f := fun (p : ℝ≥0∞) (_ : p ∈ Icc (2:ℝ≥0∞) 6) =>
          eLpNorm (Elliptic.ReferenceChart.classicalD (frameMatrix E 0) fun x : X =>
            Real.log (V.space.n (0,x))) p volume) p hp).trans hacc).trans
              (ENNReal.ofReal_le_ofReal hns)
      deriv := i₇.trans (ENNReal.ofReal_le_ofReal hks)
      curv := (hcurv.trans (mul_ofReal chartCost_pos.le le_rfl i₄)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h₀))
      frame := i₅.trans (ENNReal.ofReal_le_ofReal hks) }
  refine ⟨fun x => (hh x).1,?_⟩
  have ho := B.output m₆ m₂ hq
  have hp : 0 ≤ (outputCost K - K) * s := by
    refine mul_nonneg ?_ h₀
    have : 0 ≤ 14 + 1296 * K ^ 2 + 12 * (energyConst * sourceCost K) + 24 * (C₀ * sourceCost K) +
      24 * (1 + K) * (C₀ * sourceCost K) := by positivity
    unfold outputCost
    linarith
  refine le_trans (le_of_eq ?_) ((add_ofReal (by positivity) hp hDn ho).trans_eq
    (congrArg ENNReal.ofReal (by ring)))
  unfold temporalOutput
  simp only [add_assoc]
  rfl

end Curvature.Coulomb.Initial
