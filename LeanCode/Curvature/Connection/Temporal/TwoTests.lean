import Curvature.Connection.Temporal.PotentialArray

/-!
# Two tests of the normalized curl potential on one leaf

Lemma `st:fd038-2:potential-array`. The bounds for the entries are summed over the eighteen
independent entries and the frame directions, and the volume `ρ dx` replaces `dx`. The general form
is stated for a normal product. The final theorem is the lemma for a vacuum normal chart.
-/

open Filter MeasureTheory Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Sobolev (classicalGradient S₃ S₃_pos)
open Elliptic.ScalarChart (densityBound densityBound_pos lower_pos)
open Elliptic.ReferenceChart (Pair Entries leafNorm)

/-- The leaf norm of an array with bounded entries. -/
theorem array_leaf {ι : Type} [Fintype ι] {γ : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : Elliptic.ScalarChart.Metric γ) {F : X → EuclideanSpace ℝ ι}
    (hF : ∀ k, Continuous fun x => F x k) {p : ℝ≥0∞} (hp : 1 ≤ p) {r : ℝ}
    (h : ∀ k, eLpNorm (fun x => F x k) p volume ≤ ENNReal.ofReal r) :
    leafNorm γ p F ≤ ENNReal.ofReal (chartCost * (Fintype.card ι * r)) := by
  have h₁ := ((Elliptic.ScalarChart.comparison.{0}).choose_spec.2 γ hg).arrays _ F p hp
  have h₂ := (array_norms (μ := volume) hp fun k => (hF k).measurable).2
  refine h₁.1.trans ((mul_le_mul_right (h₂.trans (Finset.sum_le_sum fun k _ => h k)) _).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact (ENNReal.ofReal_mul chartCost_pos.le).ge

namespace NormalProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b : ℝ}

/-- `‖B‖_{6,g} + ‖TB‖_{6,g} + ‖dB‖_{2,g} + ‖dTB‖_{2,g} + ‖TdB‖_{2,g}` on one leaf. -/
def potentialNorms (N : NormalProduct C a b) (B : Event → Entries (Fin 3)) {s : ℝ}
    (hs : s ∈ Icc a b) : ℝ≥0∞ :=
  leafNorm (fun y => N.chart.gram (s,y)) 6 (fun x => B (s,x)) +
  leafNorm (fun y => N.chart.gram (s,y)) 6
    (fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x)) +
  leafNorm (fun y => N.chart.gram (s,y)) 2
    (fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x)) +
  leafNorm (fun y => N.chart.gram (s,y)) 2
    (fun x => C.derivArray (C.timeArray (B ∘ N.chart.map)) (N.leafMap hs x)) +
  leafNorm (fun y => N.chart.gram (s,y)) 2
    (fun x => C.timeArray (C.derivArray (B ∘ N.chart.map)) (N.leafMap hs x))

variable {N : NormalProduct C a b} {B : Event → Entries (Fin 3)} (hB : ChartSmooth N.Ω B)
  (hT : N.CurlTests B) (hl : ∀ z ∈ N.Ω, N.chart.n z ≤ 1) (hab : a < b) {s : ℝ}
  (hs : s ∈ Icc a b) (hg : N.chart.LeafMetric s) (hh : ∀ x : X, 1/2 ≤ N.chart.n (s,x))
  (hE : N.EnergyEntries B hs) {K σ : ℝ} (hK : 1 ≤ K) (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1)
  (hr : N.LeafInput B hs (ENNReal.ofReal (K * σ)))
include hB hT hl hab hg hE hK h₀ h₁ hr

/-- The two energies in terms of the sizes on the leaf. -/
theorem energies_le (k : Fin 3 × Pair) :
    eLpNorm (classicalGradient fun x => B (s,x) k) 2 volume ≤
        ENNReal.ofReal (energyCost K * σ) ∧
      eLpNorm (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x)) 2 volume ≤
        ENNReal.ofReal (energyCost K * σ) := by
  have hS := S₃_pos
  have hD := densityBound_pos
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hk : 0 ≤ K * σ := mul_nonneg hK₀ h₀
  have q₁ : K * σ ≤ K ^ 2 * σ := mul_le_mul_of_nonneg_right (by nlinarith) h₀
  have q₂ : (K * σ) ^ 2 ≤ K ^ 2 * σ := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg K)
  have hb : ENNReal.ofReal (54 * densityBound) * (ENNReal.ofReal (K * σ) +
      4 * ENNReal.ofReal (K * σ) ^ 2 + ENNReal.ofReal S₃ * ENNReal.ofReal (K * σ) ^ 2) ≤
        ENNReal.ofReal Elliptic.ScalarChart.lower * ENNReal.ofReal (energyCost K * σ) := by
    rw [← ENNReal.ofReal_mul lower_pos.le]
    have hp : ENNReal.ofReal (K * σ) ^ 2 ≤ ENNReal.ofReal (K ^ 2 * σ) := by
      rw [← ENNReal.ofReal_pow hk]
      exact ENNReal.ofReal_le_ofReal q₂
    have hz : 0 ≤ K ^ 2 * σ := by positivity
    refine (mul_ofReal (by positivity) le_rfl (add_ofReal (by positivity) (by positivity)
      (add_ofReal hz (by positivity) (ENNReal.ofReal_le_ofReal q₁)
        (mul_ofReal (by norm_num) (ofNat_ofReal 4) hp))
      (mul_ofReal hS.le le_rfl hp))).trans_eq (congrArg ENNReal.ofReal ?_)
    have hc := lower_pos.ne'
    unfold energyCost
    field_simp
    ring
  have hd {q : ℝ≥0∞} (h : ENNReal.ofReal Elliptic.ScalarChart.lower * q ≤
      ENNReal.ofReal Elliptic.ScalarChart.lower * ENNReal.ofReal (energyCost K * σ)) :
      q ≤ ENNReal.ofReal (energyCost K * σ) := by
    have h' := mul_le_mul_right h (ENNReal.ofReal Elliptic.ScalarChart.lower)⁻¹
    have hc := (ENNReal.ofReal_pos.mpr lower_pos).ne'
    rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,one_mul,
      one_mul] at h'
  refine ⟨hd (((entry_energy hB hT hs hg hl hr hE k).1.trans (mul_le_mul_right ?_ _)).trans hb),
    hd ((rate_energy hB hT hs hg hl hr hE k hab).1.trans hb)⟩
  exact add_le_add_left le_self_add _

include hh in
/-- The two tests on one leaf of a normal product. -/
theorem potential_bound :
    N.potentialNorms B hs ≤ ENNReal.ofReal (potentialCost K * σ) := by
  have hS := S₃_pos
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hk : 0 ≤ K * σ := mul_nonneg hK₀ h₀
  have hm := N.mem hs
  have hM := mul_nonneg (energyCost_nonneg K) h₀
  have hN := mul_nonneg (entryCost_pos hK).le h₀
  obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := entryCost_bounds hK h₀ h₁
  have hU (k : Fin 3 × Pair) := energies_le hB hT hl hab hs hg hE hK h₀ h₁ hr k
  have hW (k : Fin 3 × Pair) := entry_sizes hB hs hg hh hr k
    (rate_energy hB hT hs hg hl hr hE k hab).2 hE hl
  have hSW (k : Fin 3 × Pair) := mul_ofReal hS.le (le_refl (ENNReal.ofReal S₃)) (hU k).2
  have e₁ := array_leaf hg (F := fun x => B (s,x))
    (fun k => leaf_continuous hs (component_smooth hB k)) (p := 6) (by norm_num) fun k =>
      ((entry_energy hB hT hs hg hl hr hE k).2.trans (mul_ofReal hS.le le_rfl (hU k).1)).trans
        (ENNReal.ofReal_le_ofReal c₁)
  have e₂ := array_leaf hg (time_component hB hs) (p := 6) (by norm_num) fun k =>
    ((hW k).1.trans (mul_ofReal two_pos.le (ofNat_ofReal 2) (hSW k))).trans
      (ENNReal.ofReal_le_ofReal c₂)
  have e₃ := array_leaf hg (deriv_component hB hs) (p := 2) one_le_two fun k =>
    (((hW k.2).2 k.1).1.trans (mul_ofReal two_pos.le (ofNat_ofReal 2) (hU k.2).1)).trans
      (ENNReal.ofReal_le_ofReal c₃)
  have e₄ := array_leaf hg (deriv_time_component hB hs) (p := 2) one_le_two fun k =>
    (((hW k.2).2 k.1).2.1.trans (mul_ofReal two_pos.le (ofNat_ofReal 2)
      (add_ofReal (by positivity) (by positivity)
        (mul_ofReal two_pos.le (ofNat_ofReal 2) (hU k.2).2)
        (mul_ofReal (by norm_num) (ofNat_ofReal 4)
          (mul_ofReal hk le_rfl (hSW k.2)))))).trans (ENNReal.ofReal_le_ofReal c₄)
  have e₅ := array_leaf hg (time_deriv_component hB hs) (p := 2) one_le_two fun k =>
    (((hW k.2).2 k.1).2.2.trans (add_ofReal (by positivity) (by positivity)
      (mul_ofReal (by norm_num) (ofNat_ofReal 4) (hU k.2).2)
      (mul_ofReal (by norm_num) (ofNat_ofReal 20) (mul_ofReal hk le_rfl
        (add_ofReal hM (by positivity) (hU k.2).1
          (mul_ofReal two_pos.le (ofNat_ofReal 2) le_rfl)))))).trans
      (ENNReal.ofReal_le_ofReal c₅)
  have hc := chartCost_pos
  refine (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity) (by positivity)
    (add_ofReal (by positivity) (by positivity) (add_ofReal (by positivity) (by positivity)
      e₁ e₂) e₃) e₄) e₅).trans_eq (congrArg ENNReal.ofReal ?_)
  unfold potentialCost
  ring

end NormalProduct

namespace VacuumChart

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The matrix of the leaf metric `g(t)`. -/
def gram (V : VacuumChart) (t : ℝ) (x : X) : Matrix (Fin 3) (Fin 3) ℝ :=
  entriesL (V.space.h (t,x))

/-- The chart gives the smoothness and the symmetry, so `½I ≤ g ≤ 2I` is the only condition. -/
theorem gram_metric (V : VacuumChart) (t : V.J)
    (hg : ∀ x v : X, 1/2 * ‖v‖ ^ 2 ≤ V.space.h (t,x) v v ∧ V.space.h (t,x) v v ≤ 2 * ‖v‖ ^ 2) :
    Elliptic.ScalarChart.Metric (V.gram t) where
  smooth := entriesL.contDiff.comp
    (leaf_smooth (slab_chart.mp V.space.smooth_h) fun x => V.mem t.property x)
  symmetric x := Matrix.IsSymm.ext fun i j => V.space.h_symm (V.mem t.property x) _ _
  bounds x v := by
    rw [show v.ofLp ⬝ᵥ V.gram t x *ᵥ v.ofLp = V.space.h (t,x) v v from (entries_form _ v v).symm]
    exact hg x v

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E)

/-- The compact test equations of the normalized curl potential on every leaf,
`∫ q^{ab} D_a u D_b v dx = ∫ ρ ∑ ε_{ijl} e_j(V_l) v dx`, with `u = (B_i)_{αβ}` and
`V_l = (A_l)_{αβ}`. -/
def CurlTests (B : Event → Entries (Fin 3)) : Prop :=
  ∀ (t : V.J) (i : Fin 3) (ab : Pair) (v : X → ℝ), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∫ x, ⟪euclideanOperator (Elliptic.ScalarChart.q (V.gram t) x)
      (classicalGradient (fun y => B (t,y) (i,ab)) x),classicalGradient v x⟫ =
    ∫ x, Elliptic.ScalarChart.ρ (V.gram t) x * (∑ j, ∑ l, WeylArray.epsilon i j l *
      (setting h).d (fun q => (setting h).spatialEntries q (l,ab)) (t,x) j) * v x

theorem leafMap_eq (hC : (setting h).Coulomb) (t : V.J) (x : X) :
    (product h hC).leafMap t.property x = (t,x) :=
  (product h hC).chart.slice_eq ((product h hC).mem t.property) rfl

theorem curlTests_product (hC : (setting h).Coulomb) {B : Event → Entries (Fin 3)}
    (hT : CurlTests h B) : (product h hC).CurlTests B := by
  intro s hs i ab v hv hc
  refine (hT ⟨s,hs⟩ i ab v hv hc).trans (integral_congr_ae (.of_forall fun x => ?_))
  change _ * (∑ j, ∑ l, _ * (setting h).d _ (⟨s,hs⟩,x) j) * v x = _
  rw [← leafMap_eq h hC ⟨s,hs⟩ x]
  rfl

/-- **Lemma `st:fd038-2:potential-array`.** The constant `C₀ K` depends only on `K`. On the leaf
`t` the seven sizes are bounded by `K σ` with `0 ≤ σ ≤ 1`. -/
theorem potential_array : ∃ C₀ : ℝ → ℝ, (∀ K, 1 ≤ K → 0 < C₀ K) ∧
    ∀ (V : VacuumChart) (E : Fin 3 → Event → X) (h : SlabFrame V.space E),
    (setting h).Coulomb → ∀ B : Event → Entries (Fin 3), ChartSmooth V.space.slab B →
    CurlTests h B → ∀ (K σ : ℝ) (t : V.J), 1 ≤ K → 0 ≤ σ → σ ≤ 1 →
    (∀ x v : X, 1/2 * ‖v‖ ^ 2 ≤ V.space.h (t,x) v v ∧ V.space.h (t,x) v v ≤ 2 * ‖v‖ ^ 2) →
    (∀ x : X, 1/2 ≤ V.space.n (t,x)) →
    (∀ k : Fin 3 × Pair, MemLp (fun x : X => B (t,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => B (t,x) k) 2 volume ∧
      MemLp (fun x : X => (setting h).timeArray (B ∘ incl) (t,x) k) 6 volume ∧
      MemLp (classicalGradient fun x : X => (setting h).timeArray (B ∘ incl) (t,x) k) 2 volume) →
    eLpNorm (fun x : X => (setting h).spatialEntries (t,x)) 2 volume +
      eLpNorm (fun x : X => (setting h).spatialEntries (t,x)) 3 volume +
      eLpNorm (fun x : X => (setting h).spatialEntries (t,x)) 6 volume +
      eLpNorm (classicalGradient fun x : X => V.space.n (t,x)) 3 volume +
      eLpNorm (fun x : X => (setting h).temporalEntries (t,x)) 6 volume +
      eLpNorm (fun x : X => (setting h).timeArray (setting h).spatialEntries (t,x)) 2 volume +
      eLpNorm (fun x : X => (setting h).derivArray (B ∘ incl) (t,x)) 6 volume ≤
        ENNReal.ofReal (K * σ) →
    leafNorm (V.gram t) 6 (fun x : X => B (t,x)) +
      leafNorm (V.gram t) 6 (fun x : X => (setting h).timeArray (B ∘ incl) (t,x)) +
      leafNorm (V.gram t) 2 (fun x : X => (setting h).derivArray (B ∘ incl) (t,x)) +
      leafNorm (V.gram t) 2
        (fun x : X => (setting h).derivArray ((setting h).timeArray (B ∘ incl)) (t,x)) +
      leafNorm (V.gram t) 2
        (fun x : X => (setting h).timeArray ((setting h).derivArray (B ∘ incl)) (t,x)) ≤
        ENNReal.ofReal (C₀ K * σ) := by
  refine ⟨potentialCost,fun K => potentialCost_pos,?_⟩
  intro V E h hC B hB hT K σ t hK h₀ h₁ hg hh hE hr
  have hj : (product h hC).leafMap t.property = fun x => (t,x) :=
    funext (leafMap_eq h hC t)
  have hr' : (product h hC).LeafInput B t.property (ENNReal.ofReal (K * σ)) := by
    constructor
    · exact ENNReal.ofReal_ne_top
    all_goals
      first
      | rw [hj]
      | skip
      refine le_trans ?_ hr
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_self_add))))
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_add_self))))
    · exact le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))
    · exact le_add_right (le_add_right (le_add_right le_add_self))
    · exact le_add_right (le_add_right le_add_self)
    · exact le_add_right le_add_self
    · exact le_add_self
  have hE' : (product h hC).EnergyEntries B t.property := by
    intro k
    rw [hj]
    exact hE k
  have hb := NormalProduct.potential_bound (N := product h hC) hB (curlTests_product h hC hT)
    V.lapse_le V.pos t.property (V.gram_metric t hg) hh hE' hK h₀ h₁ hr'
  rw [NormalProduct.potentialNorms,hj] at hb
  exact hb

end VacuumChart

end Curvature.Connection.Temporal
