import Curvature.Connection.Temporal.PotentialLeaf

/-!
# Bounds for the entries of the curl potential on one leaf

For `st:fd038-2:potential-array`. The two energies bound an entry `u` and its time derivative `∂ₜu`.
The derivatives `T u`, `e_m u`, `e_m (T u)` and `T (e_m u)` are then combinations of the two
gradients, of `Dn` and of the time derivative of the frame.
-/

open Filter MeasureTheory Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.NormalProduct

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient S₃ S₃_pos)
open Elliptic.ScalarChart (densityBound densityBound_pos)
open Elliptic.ReferenceChart (Pair Entries lowered)
open LeafEquation (LeafSizes)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b)

/-- The leaf through `s` as a map into the spacetime. -/
abbrev leafMap {s : ℝ} (hs : s ∈ Icc a b) : X → M := N.chart.slice (N.mem hs)

section Entries

variable {N} {B : Event → Entries (Fin 3)} (hB : ChartSmooth N.Ω B) (k : Fin 3 × Pair)
include hB

theorem time_entry (p : M) : C.timeArray (B ∘ N.chart.map) p k =
    (N.chart.n (N.chart.map p))⁻¹ * dot N.Ω (fun z => B z k) (N.chart.map p) :=
  N.chart.T_eq (component_smooth hB k) p

theorem deriv_entry (p : M) (m : Fin 3) : C.derivArray (B ∘ N.chart.map) p (m,k) =
    ⟪spaceGrad N.Ω (fun z => B z k) (N.chart.map p),N.chart.frame m (N.chart.map p)⟫ :=
  (N.chart.d_eq (component_smooth hB k) p m).trans
    (spaceGrad_pair (component_smooth hB k) _ _ (N.chart.mem p))

theorem time_smooth : ChartSmooth N.Ω fun z =>
    (N.chart.n z)⁻¹ * dot N.Ω (fun z => B z k) z :=
  (N.chart.smooth_n.inv fun _ hz => (N.chart.n_pos hz).ne').mul
    (dot_smooth (component_smooth hB k) N.chart.unique)

theorem deriv_time_entry (p : M) (m : Fin 3) :
    C.derivArray (C.timeArray (B ∘ N.chart.map)) p (m,k) =
      ⟪spaceGrad N.Ω (fun z => (N.chart.n z)⁻¹ * dot N.Ω (fun z => B z k) z) (N.chart.map p),
        N.chart.frame m (N.chart.map p)⟫ := by
  refine Eq.trans ?_ ((N.chart.d_eq (time_smooth hB k) p m).trans
    (spaceGrad_pair (time_smooth hB k) _ _ (N.chart.mem p)))
  exact congrArg (fun f => C.d f p m) (funext fun q => time_entry hB k q)

theorem time_deriv_entry (p : M) (m : Fin 3) :
    C.timeArray (C.derivArray (B ∘ N.chart.map)) p (m,k) = (N.chart.n (N.chart.map p))⁻¹ *
      (⟪spaceGrad N.Ω (dot N.Ω fun z => B z k) (N.chart.map p),N.chart.frame m (N.chart.map p)⟫ +
        ⟪spaceGrad N.Ω (fun z => B z k) (N.chart.map p),
          dot N.Ω (N.chart.frame m) (N.chart.map p)⟫) := by
  have hu := component_smooth hB k
  have hm := N.chart.mem p
  have hs : ChartSmooth N.Ω fun z =>
      ⟪spaceGrad N.Ω (fun z => B z k) z,N.chart.frame m z⟫ :=
    (((spaceGrad_smooth hu N.chart.unique).map (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).contDiff).eval
      (N.chart.smooth_frame m))
  have h := N.chart.T_eq hs p
  have he : C.timeArray (C.derivArray (B ∘ N.chart.map)) p (m,k) =
      C.T ((fun z => ⟪spaceGrad N.Ω (fun z => B z k) z,N.chart.frame m z⟫) ∘ N.chart.map) p :=
    congrArg (fun f => C.T f p) (funext fun q => deriv_entry hB k q m)
  rw [he,h]
  congr 1
  have hd := ((spaceGrad_smooth hu N.chart.unique).has hm).inner ℝ ((N.chart.smooth_frame m).has hm)
  have hv := DFunLike.congr_fun (hd.fderivWithin (N.chart.unique _ hm)) ((1:ℝ),(0:X))
  refine hv.trans ?_
  rw [← spaceGrad_dot hu N.chart.unique hm (N.closure_interior hm),add_comm]
  rfl

/-- The coordinate gradient is bounded by the frame derivatives. -/
theorem gradient_le_deriv {s : ℝ} (hg : N.chart.LeafMetric s) {x : X} {p : M}
    (hp : N.chart.map p = (s,x)) : ‖spaceGrad N.Ω (fun z => B z k) (s,x)‖ ≤
      2 * ‖C.derivArray (B ∘ N.chart.map) p‖ := by
  have hz : (s,x) ∈ N.Ω := hp ▸ N.chart.mem p
  set G := spaceGrad N.Ω (fun z => B z k) (s,x)
  have h₁ := (hg.frame_bounds (N.chart.columns_ortho hz) G).2.1
  have h₂ : ‖euclideanOperator (N.chart.columns (s,x))ᵀ G‖ ≤
      ‖C.derivArray (B ∘ N.chart.map) p‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun m _ => ?_
    have he : euclideanOperator (N.chart.columns (s,x))ᵀ G m =
        C.derivArray (B ∘ N.chart.map) p (m,k) := by
      rw [deriv_entry hB k p m,hp,PiLp.inner_apply]
      rfl
    rw [he]
    exact Finset.single_le_sum (f := fun k' => (C.derivArray (B ∘ N.chart.map) p (m,k')) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h₃ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₄ : 0 < √2 := by positivity
  have h₅ := (inv_mul_le_iff₀ h₄).mp (h₁.trans h₂)
  exact h₅.trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))

end Entries

section Leaf

variable {N} {s : ℝ} (hs : s ∈ Icc a b)

include hs in
theorem leaf_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}
    (hf : ChartSmooth N.Ω f) : Continuous fun x : X => f (s,x) :=
  (leaf_smooth hf (N.mem hs)).continuous

theorem spatial_continuous : Continuous fun x => C.spatialEntries (N.leafMap hs x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine (leaf_continuous hs (N.chart.entry_smooth k.1.succ k.2.val.1 k.2.val.2)).congr fun x => ?_
  have h := N.chart.entry_eq k.1.succ k.2.val.1 k.2.val.2 (N.leafMap hs x)
  rw [N.chart.map_slice] at h
  exact h.symm

theorem temporal_continuous : Continuous fun x => C.temporalEntries (N.leafMap hs x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine (leaf_continuous hs (N.chart.entry_smooth 0 k.2.val.1 k.2.val.2)).congr fun x => ?_
  have h := N.chart.entry_eq 0 k.2.val.1 k.2.val.2 (N.leafMap hs x)
  rw [N.chart.map_slice] at h
  exact h.symm

theorem rate_continuous :
    Continuous fun x => C.timeArray C.spatialEntries (N.leafMap hs x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have hf := N.chart.entry_smooth k.1.succ k.2.val.1 k.2.val.2
  refine (leaf_continuous hs ((N.chart.smooth_n.inv fun z hz => (N.chart.n_pos hz).ne').mul
    (dot_smooth hf N.chart.unique))).congr fun x => ?_
  have h := N.chart.T_eq hf (N.leafMap hs x)
  rw [N.chart.map_slice,← N.chart.spatial_entry] at h
  exact h.symm

end Leaf

variable (B : Event → Entries (Fin 3))

/-- The membership hypotheses for the independent entries of `B` and `TB` on one leaf. -/
def EnergyEntries {s : ℝ} (hs : s ∈ Icc a b) : Prop := ∀ k : Fin 3 × Pair,
  MemLp (fun x => B (s,x) k) 6 volume ∧ MemLp (classicalGradient fun x => B (s,x) k) 2 volume ∧
  MemLp (fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k) 6 volume ∧
  MemLp (classicalGradient fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k) 2 volume

/-- Bounds of the sizes on one leaf by a common number. -/
structure LeafInput {s : ℝ} (hs : s ∈ Icc a b) (r : ℝ≥0∞) : Prop where
  finite : r ≠ ⊤
  two : eLpNorm (fun x => C.spatialEntries (N.leafMap hs x)) 2 volume ≤ r
  three : eLpNorm (fun x => C.spatialEntries (N.leafMap hs x)) 3 volume ≤ r
  six : eLpNorm (fun x => C.spatialEntries (N.leafMap hs x)) 6 volume ≤ r
  lapse : eLpNorm (classicalGradient fun x => N.chart.n (s,x)) 3 volume ≤ r
  temporal : eLpNorm (fun x => C.temporalEntries (N.leafMap hs x)) 6 volume ≤ r
  rate : eLpNorm (fun x => C.timeArray C.spatialEntries (N.leafMap hs x)) 2 volume ≤ r
  frame : eLpNorm (fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x)) 6 volume ≤ r

variable {N B}

theorem LeafInput.sizes {s : ℝ} {hs : s ∈ Icc a b} {r : ℝ≥0∞} (h : N.LeafInput B hs r) :
    LeafSizes (fun x => ‖C.spatialEntries (N.leafMap hs x)‖)
      (fun x => ‖C.temporalEntries (N.leafMap hs x)‖)
      (fun x => ‖C.timeArray C.spatialEntries (N.leafMap hs x)‖) r where
  space := (spatial_continuous hs).norm.aestronglyMeasurable
  time := (temporal_continuous hs).norm.aestronglyMeasurable
  rate := (rate_continuous hs).norm.aestronglyMeasurable
  two := (eLpNorm_norm _).trans_le h.two
  three := (eLpNorm_norm _).trans_le h.three
  six := (eLpNorm_norm _).trans_le h.six
  temporal := (eLpNorm_norm _).trans_le h.temporal
  derivative := (eLpNorm_norm _).trans_le h.rate

section Energies

variable (hB : ChartSmooth N.Ω B) (hT : N.CurlTests B) {s : ℝ} (hs : s ∈ Icc a b)
  (hg : N.chart.LeafMetric s) (hl : ∀ z ∈ N.Ω, N.chart.n z ≤ 1) {r : ℝ≥0∞}
  (hr : N.LeafInput B hs r) (hE : N.EnergyEntries B hs) (k : Fin 3 × Pair)
include hB

/-- The leaf functions of `T u`. -/
theorem time_leaf (x : X) : C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k =
    (N.chart.n (s,x))⁻¹ * dot N.Ω (fun z => B z k) (s,x) := by
  rw [time_entry hB k,N.chart.map_slice]

include hT hg hl hr hE

/-- The energy of an entry. -/
theorem entry_energy :
    ENNReal.ofReal Elliptic.ScalarChart.lower *
        eLpNorm (classicalGradient fun x => B (s,x) k) 2 volume ≤
      ENNReal.ofReal (54 * densityBound) * (r + ENNReal.ofReal S₃ * r ^ 2) ∧
    eLpNorm (fun x => B (s,x) k) 6 volume ≤
      ENNReal.ofReal S₃ * eLpNorm (classicalGradient fun x => B (s,x) k) 2 volume := by
  have hm := N.mem hs
  have hu := component_smooth hB k
  have hD := densityBound_pos
  have hS (x : X) := N.chart.sizes (N.leafMap hs x) (hl _ (N.chart.mem _))
  refine LeafEquation.first_energy (Q := fun x => N.chart.flux (s,x))
    (F := fun x => N.chart.sourceField k.1 k.2.val.1 k.2.val.2 (s,x))
    (f := fun x => N.chart.sourceScalar k.1 k.2.val.1 k.2.val.2 (s,x))
    Elliptic.ScalarChart.lower_pos (leaf_continuous hs N.chart.flux_smooth) hg.form
    (fun x => (hg.bounds_q x).2.2.2) hr.finite hr.sizes (leaf_smooth hu hm) (hE k).1 (hE k).2.1
    (leaf_continuous hs (N.chart.sourceField_smooth _ _ _)).aestronglyMeasurable
    (leaf_continuous hs (N.chart.sourceScalar_smooth _ _ _)).aestronglyMeasurable
    (fun x => ?_) (fun x => ?_) fun v hv hc => ?_
  · have h := hS x
    rw [N.chart.map_slice] at h
    refine (N.chart.sourceField_le hg h (hm x) _ _ _).trans ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have h := hS x
    rw [N.chart.map_slice] at h
    refine (N.chart.sourceScalar_le hg h (hm x) _ _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine Eq.trans ?_ (flux_tests hB hT k hs hv hc)
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪euclideanOperator (N.chart.flux (s,x)) _ + _,_⟫ = _
    rw [spaceGrad_leaf hu hm]
    rfl

/-- The energy of the time derivative of an entry. -/
theorem rate_energy (hab : a < b) :
    ENNReal.ofReal Elliptic.ScalarChart.lower *
        eLpNorm (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x)) 2 volume ≤
      ENNReal.ofReal (54 * densityBound) * (r + 4 * r ^ 2 + ENNReal.ofReal S₃ * r ^ 2) ∧
    eLpNorm (fun x => dot N.Ω (fun z => B z k) (s,x)) 6 volume ≤ ENNReal.ofReal S₃ *
      eLpNorm (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x)) 2 volume := by
  have hm := N.mem hs
  have hu := component_smooth hB k
  have hD := densityBound_pos
  have hS (x : X) := N.chart.sizes (N.leafMap hs x) (hl _ (N.chart.mem _))
  have hw : ChartSmooth N.Ω (dot N.Ω fun z => B z k) := dot_smooth hu N.chart.unique
  obtain ⟨_,_,t₆,t₂⟩ := hE k
  have ht : ContDiff ℝ ∞ fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k := by
    rw [show (fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k) = _ from
      funext (time_leaf hB hs k)]
    exact leaf_smooth (time_smooth hB k) hm
  obtain ⟨w₆,w₂⟩ := LeafEquation.multiple_energy (leaf_smooth N.chart.smooth_n hm)
    (fun x => (N.chart.n_pos (hm x)).le) (fun x => hl _ (hm x)) ht
    (w := fun x => dot N.Ω (fun z => B z k) (s,x)) (fun x => by
      rw [time_leaf hB hs k x,mul_inv_cancel_left₀ (N.chart.n_pos (hm x)).ne'])
    (hr.lapse.trans_lt hr.finite.lt_top).ne t₆ t₂
  have hG : Continuous fun x : X => spaceGrad N.Ω (fun z => B z k) (s,x) :=
    leaf_continuous hs (spaceGrad_smooth hu N.chart.unique)
  have hR : ChartSmooth N.Ω (N.rateField B k) :=
    (((dot_smooth N.chart.flux_smooth N.chart.unique).map applyL.contDiff).eval
      (spaceGrad_smooth hu N.chart.unique)).add
        (dot_smooth (N.chart.sourceField_smooth _ _ _) N.chart.unique)
  refine LeafEquation.second_energy (Q := fun x => N.chart.flux (s,x))
    (d := fun x => ‖spaceGrad N.Ω (fun z => B z k) (s,x)‖)
    (F := fun x => N.rateField B k (s,x))
    (f := fun x => dot N.Ω (N.chart.sourceScalar k.1 k.2.val.1 k.2.val.2) (s,x))
    Elliptic.ScalarChart.lower_pos (leaf_continuous hs N.chart.flux_smooth) hg.form
    (fun x => (hg.bounds_q x).2.2.2) hr.finite hr.sizes (leaf_smooth hw hm) w₆ w₂
    hG.norm.aestronglyMeasurable ?_ (leaf_continuous hs hR).aestronglyMeasurable
    (leaf_continuous hs (dot_smooth (N.chart.sourceScalar_smooth _ _ _)
      N.chart.unique)).aestronglyMeasurable (fun x => ?_) (fun x => ?_) fun v hv hc => ?_
  · have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (c := 2)
      (f := fun x : X => ‖spaceGrad N.Ω (fun z => B z k) (s,x)‖)
      (g := fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x)) (.of_forall fun x => by
        rw [norm_norm]
        exact gradient_le_deriv hB k hg (N.chart.map_slice _ x)) 6
    rw [ENNReal.ofReal_ofNat] at h
    exact h.trans (mul_le_mul_right hr.frame _)
  · have h := hS x
    have hp : N.chart.map (N.leafMap hs x) = (s,x) := N.chart.map_slice _ x
    rw [hp] at h
    have h₁ := N.chart.flux_dot_le hg hp (hl _ (hm x)) h (spaceGrad N.Ω (fun z => B z k) (s,x))
    have h₂ := N.chart.sourceField_dot_le hg hp (hl _ (hm x)) h k.1 k.2.val.1 k.2.val.2
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have q₁ : 0 ≤ ‖C.spatialEntries (N.leafMap hs x)‖ *
      ‖spaceGrad N.Ω (fun z => B z k) (s,x)‖ := by positivity
    have q₂ : 0 ≤ ‖C.timeArray C.spatialEntries (N.leafMap hs x)‖ +
      ‖C.spatialEntries (N.leafMap hs x)‖ * ‖C.spatialEntries (N.leafMap hs x)‖ +
      ‖C.spatialEntries (N.leafMap hs x)‖ * ‖C.temporalEntries (N.leafMap hs x)‖ := by positivity
    nlinarith [mul_nonneg hD.le q₁,mul_nonneg hD.le q₂]
  · have h := hS x
    have hp : N.chart.map (N.leafMap hs x) = (s,x) := N.chart.map_slice _ x
    rw [hp] at h
    refine (N.chart.sourceScalar_dot_le hg hp h _ _ _).trans_eq ?_
    rw [Real.norm_of_nonneg (by positivity)]
  · refine Eq.trans ?_ (rate_tests hB hab hT k hs hv hc)
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪euclideanOperator (N.chart.flux (s,x)) _ + _,_⟫ = _
    rw [spaceGrad_leaf hw hm]
    rfl

end Energies

end Curvature.Connection.Temporal.NormalProduct
