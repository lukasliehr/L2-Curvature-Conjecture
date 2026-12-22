import Curvature.Optical.Massive.Correction.Energy.Inclusion

/-!
# Real energy maps for the corrected resolvent

For `st:fd112-2:resolvent` insert the real datum into the actual
complex block and then its real ambient list. At the output read
back the differentiated block before applying its real projection.
Both steps carry the weak derivative and every continuous trace.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Euclidean (energy energy_of_ae energy_finite_iff)
open Massive (Family Ambient)
open Massive.EnergySpace (Data components components_iff post post_value map_size)
open Massive.FaceTraces (Encoding)
open Sobolev (L2Class)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

variable {s C₀ h η : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (χ : Cutoff) (F : Family C₀ h η s)
    (J : Encoding W p q)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 700000

def insertCost (C₀ : ℝ) (_J : Encoding W p q) (j : V →L[ℝ] W) :=
  Massive.Correction.Energy.cost C₀ p q * 20 * ‖j‖

def projectCost (C₀ : ℝ) (_J : Encoding W p q) (π : W →L[ℝ] V) :=
  20 * ‖π‖ * Massive.EnergySpace.cost C₀ p q

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem insertCost_nonneg (C₀ : ℝ) (j : V →L[ℝ] W) : 0 ≤ insertCost C₀ J j := by
  have hc := Massive.Correction.Energy.cost_pos C₀ p q
  unfold insertCost
  positivity

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem projectCost_nonneg (C₀ : ℝ) (π : W →L[ℝ] V) : 0 ≤ projectCost C₀ J π := by
  have hc := Massive.EnergySpace.cost_pos C₀ p q
  unfold projectCost
  positivity

omit [CompleteSpace W] in
include χ in
theorem insert_energy (j : V →L[ℝ] W) {Z d : ℝ × X → V}
    (hZ : energy s Z < ⊤) (hd : Hodge.WeakTime s Z d) :
    ∃ e : Data F (J.bundle F) (J.incl ∘ j ∘ Z),
      e.components.derivative =ᵐ[slab s] J.incl ∘ j ∘ d ∧
      (∀ U, Hodge.TimeValue s Z U → ∀ t : Time s, e.components.trace t =
        J.incl.toContinuousLinearMap.compLpL 2 volume (j.compLpL 2 volume (U t))) ∧
      e.size ≤ ENNReal.ofReal (insertCost C₀ J j) * energy s Z := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨u,hu⟩ := (energy_finite_iff Z).mp hZ
  have hj : (post j u).v =ᵐ[slab s] j ∘ Z := hu.symm.fun_comp j
  let a := components (post j u) hj
  obtain ⟨e,ht,he,hb⟩ := Massive.Correction.Energy.lift J F χ a
  refine ⟨e,he.trans ?_,fun U hU t => ?_,hb.trans ?_⟩
  · have hh : u.dt =ᵐ[slab s] d := by
      rw [Sharp.slab_open] at hu ⊢
      exact u.time_weak.eq_of_source hd hu.symm
    exact hh.fun_comp (J.incl ∘ j)
  · have hv := (Massive.EnergySpace.timeValue u).unique (hU.congr hu) F.time.1 t.property
    rw [ht,← hv,← post_value j u t.property]
    rfl
  · have hc := Massive.Correction.Energy.cost_pos C₀ p q
    rw [insertCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_ofNat,energy_of_ae hu]
    exact (mul_le_mul_right ((a.equivalent hj).1.trans (map_size χ j u)) _).trans_eq
      (by simp only [mul_assoc])

omit [FiniteDimensional ℂ W] in
include χ in
theorem project_energy (π : W →L[ℝ] V) {v : ℝ × X → Ambient p q} (e : Data F (J.bundle F) v) :
    ∃ y : ℝ × X → W, StronglyMeasurable y ∧
      Hodge.WeakTime s (π ∘ y) (π ∘ J.read ∘ e.components.derivative) ∧
      Hodge.TimeValue s (π ∘ y)
        ((π.comp J.read).compLpL 2 volume ∘ e.components.trace) ∧
      energy s (π ∘ y) ≤ ENNReal.ofReal (projectCost C₀ J π) * e.size := by
  obtain ⟨u,hu⟩ := (components_iff F.time.1).mpr ⟨e.components⟩
  let T := π.comp J.read
  have hn : ‖T‖ ≤ ‖π‖ :=
    (π.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) J.read_bound)
  have he : T ∘ v =ᵐ[slab s] (post T u).v := hu.fun_comp T
  refine ⟨J.read ∘ u.v,J.read.continuous.comp_stronglyMeasurable u.v_measurable,?_,?_,?_⟩
  · exact (e.components.weak.postcomp T).congr
      (by rw [← Sharp.slab_open]; exact he) EventuallyEq.rfl
  · have hv : Hodge.TimeValue s (T ∘ v) (T.compLpL 2 volume ∘ e.components.trace) := by
      refine ⟨(T.compLpL 2 volume).continuous.comp_continuousOn e.components.value.continuous,?_⟩
      filter_upwards [e.components.value.ae] with t ht
      exact (T.coeFn_compLpL _).trans (ht.fun_comp T)
    exact hv.congr he
  · have hu' := e.euclidean
    rw [energy_of_ae hu] at hu'
    have hc := Massive.EnergySpace.cost_pos C₀ p q
    change energy s (post T u).v ≤ _
    rw [energy_of_ae (u := post T u) EventuallyEq.rfl,projectCost,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),
      ENNReal.ofReal_ofNat,mul_assoc]
    exact (map_size χ T u).trans (mul_le_mul'
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hn) _) hu')

end Curvature.Optical.Bootstrap.Resolvent
