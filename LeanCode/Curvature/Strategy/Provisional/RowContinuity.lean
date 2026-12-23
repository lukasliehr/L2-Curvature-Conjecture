import Curvature.Strategy.Provisional.RowContinuity.Increments
import Curvature.Strategy.Provisional.Tails

/-!
# Continuity of the running optical rows

Lemma `st:fd152-4:row-continuity`. If the section norms of `𝓔` are at most `M₂`, the lengths of
`χ,d,κ̄,ζ,τ,b-1` at most `M ≥ 1` and the cap norms of `χ,ζ` in `L²(dA₀)` and `L⁴(dA₀)` are uniformly
bounded, then the running rows are finite, nondecreasing and continuous on `[0,S]`. Their finite
values grow over `[r,r']` with `Δ = r'-r` by at most `4M√Δ`, `6M₂√Δ+4M²Δ` and `3M₂√Δ`. The last
result applies the lemma with the bounds of `st:a28-optical-prefix:tails`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL nablaP)
open Aggregation.PrefixData (chi_joint zeta_joint joint_derivatives joint_length)
open Optical
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau)

variable {S Λ : ℝ}

namespace RowContinuity

variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {c r r' M₂ M : ℝ} {C₀ : ℝ≥0∞}

/-! ### The rows of one face -/

private theorem mul_ofReal (n : ℕ) (x : ℝ) :
    (n : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (n*x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]

theorem rayRow_append (H : RowAssumptions T M₂ M C₀) (h0 : 0 ≤ r) (hr : r ≤ r') (hS : r' ≤ S) :
    rayRow T σ θ c r' ≤ rayRow T σ θ c r + ENNReal.ofReal (4*M*√(r'-r)) := by
  have hM : 0 ≤ M := zero_le_one.trans H.one
  have h (i : Fin 4) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) := (H.lengths σ θ t ht x).1 i
  have h₁ := rayNorm_append (c := c) hM h0 hr hS (F := chiField T σ θ) (h 0)
  have h₂ := rayNorm_append (c := c) hM h0 hr hS (F := defectField T σ θ) (h 1)
  have h₃ := rayNorm_append (c := c) hM h0 hr hS (F := kappaBarField T σ θ) (h 2)
  have h₄ := rayNorm_append (c := c) hM h0 hr hS (F := zetaField T σ θ) (h 3)
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
  have he := mul_ofReal 4 (M*√(r'-r))
  rw [show ((4:ℕ):ℝ)*(M*√(r'-r)) = 4*M*√(r'-r) by push_cast; ring] at he
  rw [rayRow,← he]
  push_cast
  ring

/-- A bound for the norms of a field on all sections of a face. -/
def SectionBound (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c M₂ : ℝ) {k : ℕ}
    (F : SlotField k) : Prop :=
  ∀ t ∈ Icc 0 S, eLpNorm (fun x => (T.phase σ).size (t,x) θ (F (t,x))) 2 (faceArea T σ θ c t) ≤
    ENNReal.ofReal M₂

/-- The three bulk norms of `F`, `∇_PF` and `∇_L^PF`. -/
private theorem three_append (h : UniformDatum T Λ) (h₂ : 0 ≤ M₂) (h0 : 0 ≤ r) (hr : r ≤ r')
    (hS : r' ≤ S) {k : ℕ} {F : SlotField k} {G : SlotField (k+1)} {G' : SlotField k}
    (c₁ : ContinuousOn (fun p => (T.phase σ).size p θ (F p)) (Icc 0 S ×ˢ univ))
    (c₂ : ContinuousOn (fun p => (T.phase σ).size p θ (G p)) (Icc 0 S ×ˢ univ))
    (c₃ : ContinuousOn (fun p => (T.phase σ).size p θ (G' p)) (Icc 0 S ×ˢ univ))
    (b₁ : SectionBound T σ θ c M₂ F) (b₂ : SectionBound T σ θ c M₂ G)
    (b₃ : SectionBound T σ θ c M₂ G') :
    bulkNorm T σ θ c r' 2 F + bulkNorm T σ θ c r' 2 G + bulkNorm T σ θ c r' 2 G' ≤
      bulkNorm T σ θ c r 2 F + bulkNorm T σ θ c r 2 G + bulkNorm T σ θ c r 2 G' +
        3 * ENNReal.ofReal (M₂*√(r'-r)) := by
  have a₁ := bulk_append h h₂ h0 hr hS c₁ b₁
  have a₂ := bulk_append h h₂ h0 hr hS c₂ b₂
  have a₃ := bulk_append h h₂ h0 hr hS c₃ b₃
  refine (add_le_add (add_le_add a₁ a₂) a₃).trans_eq ?_
  ring

theorem chi_append (h : UniformDatum T Λ) (H : RowAssumptions T M₂ M C₀) (h0 : 0 ≤ r) (hr : r ≤ r')
    (hS : r' ≤ S) : shearRow T σ θ c r' ≤
      shearRow T σ θ c r + 3 * ENNReal.ofReal (M₂*√(r'-r)) := by
  have hd := joint_derivatives (chi_joint T σ)
  have b₁ : SectionBound T σ θ c M₂ (chiField T σ θ) := fun t ht =>
    H.slices σ θ c t ht ⟨2,T.chi σ⟩ (.head _)
  have b₂ : SectionBound T σ θ c M₂ (nablaP (T.phase σ) θ (chiField T σ θ)) := fun t ht =>
    H.slices σ θ c t ht ⟨3,fun p θ => nablaP (T.phase σ) θ (fun q => T.chi σ q θ) p⟩
      (.tail _ (.tail _ (.head _)))
  have b₃ : SectionBound T σ θ c M₂ (nablaL (T.phase σ) θ (chiField T σ θ)) := fun t ht =>
    H.slices σ θ c t ht ⟨2,fun p θ => nablaL (T.phase σ) θ (fun q => T.chi σ q θ) p⟩
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact three_append h H.nonneg h0 hr hS (joint_length (chi_joint T σ) θ) (joint_length hd.1 θ)
    (joint_length hd.2 θ) b₁ b₂ b₃

theorem zeta_append (h : UniformDatum T Λ) (H : RowAssumptions T M₂ M C₀) (h0 : 0 ≤ r)
    (hr : r ≤ r') (hS : r' ≤ S) :
    bulkNorm T σ θ c r' 2 (zetaField T σ θ) +
        bulkNorm T σ θ c r' 2 (nablaP (T.phase σ) θ (zetaField T σ θ)) +
          bulkNorm T σ θ c r' 2 (nablaL (T.phase σ) θ (zetaField T σ θ)) ≤
      bulkNorm T σ θ c r 2 (zetaField T σ θ) +
        bulkNorm T σ θ c r 2 (nablaP (T.phase σ) θ (zetaField T σ θ)) +
          bulkNorm T σ θ c r 2 (nablaL (T.phase σ) θ (zetaField T σ θ)) +
            3 * ENNReal.ofReal (M₂*√(r'-r)) := by
  have hd := joint_derivatives (zeta_joint T σ)
  have b₁ : SectionBound T σ θ c M₂ (zetaField T σ θ) := fun t ht =>
    H.slices σ θ c t ht ⟨1,T.zeta σ⟩ (.tail _ (.head _))
  have b₂ : SectionBound T σ θ c M₂ (nablaP (T.phase σ) θ (zetaField T σ θ)) := fun t ht =>
    H.slices σ θ c t ht ⟨2,fun p θ => nablaP (T.phase σ) θ (fun q => T.zeta σ q θ) p⟩
      (.tail _ (.tail _ (.tail _ (.head _))))
  have b₃ : SectionBound T σ θ c M₂ (nablaL (T.phase σ) θ (zetaField T σ θ)) := fun t ht =>
    H.slices σ θ c t ht ⟨1,fun p θ => nablaL (T.phase σ) θ (fun q => T.zeta σ q θ) p⟩
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  exact three_append h H.nonneg h0 hr hS (joint_length (zeta_joint T σ) θ) (joint_length hd.1 θ)
    (joint_length hd.2 θ) b₁ b₂ b₃

theorem supremumRow_append (h : UniformDatum T Λ) (H : RowAssumptions T M₂ M C₀) (h0 : 0 ≤ r)
    (hr : r ≤ r') (hS : r' ≤ S) : supremumRow T σ θ c r' ≤
      supremumRow T σ θ c r + ENNReal.ofReal (6*M₂*√(r'-r) + 4*M^2*(r'-r)) := by
  have hM : 0 ≤ M := zero_le_one.trans H.one
  have hΔ : 0 ≤ r'-r := sub_nonneg.mpr hr
  have hδ : 0 ≤ 2*M^2*(r'-r) := by positivity
  have hm (γ : ℝ → Space) (hγ : IsRay T σ θ c γ) (t : ℝ) (ht : t ∈ Icc r r') :
      |tau (T.phase σ) (t,γ t) θ - tau (T.phase σ) (r,γ r) θ| ≤ 2*M^2*(r'-r) ∧
        |T.b σ (t,γ t) θ - T.b σ (r,γ r) θ| ≤ 2*M^2*(r'-r) := by
    have hq := ray_modulus h H hγ (t := t) (t' := r) ⟨h0.trans ht.1,ht.2.trans hS⟩
      ⟨h0,hr.trans hS⟩
    have hle : 2*M^2*|t-r| ≤ 2*M^2*(r'-r) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      gcongr
      exact ht.2
    exact ⟨hq.1.trans hle,hq.2.trans hle⟩
  have a₁ := chi_append (σ := σ) (θ := θ) (c := c) h H h0 hr hS
  have a₂ := zeta_append (σ := σ) (θ := θ) (c := c) h H h0 hr hS
  have a₃ := pointSup_append (σ := σ) (θ := θ) (c := c) h h0 hr hS hδ
    (m := fun p => tau (T.phase σ) p θ) fun γ hγ t ht => (hm γ hγ t ht).1
  have a₄ := pointSup_append (σ := σ) (θ := θ) (c := c) h h0 hr hS hδ
    (m := fun p => T.b σ p θ - 1) fun γ hγ t ht => by
      rw [sub_sub_sub_cancel_right]
      exact (hm γ hγ t ht).2
  have he : ENNReal.ofReal (6*M₂*√(r'-r) + 4*M^2*(r'-r)) =
      6 * ENNReal.ofReal (M₂*√(r'-r)) + 2 * ENNReal.ofReal (2*M^2*(r'-r)) := by
    have h₂ := H.nonneg
    have e₁ := mul_ofReal 6 (M₂*√(r'-r))
    have e₂ := mul_ofReal 2 (2*M^2*(r'-r))
    push_cast at e₁ e₂
    rw [e₁,e₂,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [he,supremumRow,supremumRow,faceEnergy,faceEnergy,faceEnergy,faceEnergy]
  rw [shearRow,shearRow] at a₁
  calc _ = (bulkNorm T σ θ c r' 2 (chiField T σ θ) +
        bulkNorm T σ θ c r' 2 (nablaP (T.phase σ) θ (chiField T σ θ)) +
          bulkNorm T σ θ c r' 2 (nablaL (T.phase σ) θ (chiField T σ θ))) +
        (bulkNorm T σ θ c r' 2 (zetaField T σ θ) +
          bulkNorm T σ θ c r' 2 (nablaP (T.phase σ) θ (zetaField T σ θ)) +
            bulkNorm T σ θ c r' 2 (nablaL (T.phase σ) θ (zetaField T σ θ))) +
        (capNorm T σ θ c 2 (chiField T σ θ) + capNorm T σ θ c 4 (chiField T σ θ) +
          capNorm T σ θ c 2 (zetaField T σ θ) + capNorm T σ θ c 4 (zetaField T σ θ)) +
        pointSup T σ θ c r' (fun p => tau (T.phase σ) p θ) +
          pointSup T σ θ c r' (fun p => T.b σ p θ - 1) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add a₁ a₂) le_rfl) a₃) a₄
    _ = _ := by ring

theorem shearRow_append (h : UniformDatum T Λ) (H : RowAssumptions T M₂ M C₀) (h0 : 0 ≤ r)
    (hr : r ≤ r') (hS : r' ≤ S) :
    shearRow T σ θ c r' ≤ shearRow T σ θ c r + ENNReal.ofReal (3*M₂*√(r'-r)) := by
  have he := mul_ofReal 3 (M₂*√(r'-r))
  push_cast at he
  rw [mul_assoc,← he]
  exact chi_append h H h0 hr hS

/-! ### The running rows -/

/-- The increments of the three rows over a time `Δ`. -/
def modulus (M₂ M : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun Δ => 4*M*√Δ,fun Δ => 6*M₂*√Δ + 4*M^2*Δ,fun Δ => 3*M₂*√Δ]

theorem modulus_continuous (M₂ M : ℝ) (i : Fin 3) : Continuous (modulus M₂ M i) ∧
    modulus M₂ M i 0 = 0 := by
  fin_cases i
  · exact ⟨continuous_const.mul Real.continuous_sqrt,by simp [modulus]⟩
  · exact ⟨(continuous_const.mul Real.continuous_sqrt).add (continuous_const.mul continuous_id),
      by simp [modulus]⟩
  · exact ⟨continuous_const.mul Real.continuous_sqrt,by simp [modulus]⟩

theorem modulus_nonneg (h₂ : 0 ≤ M₂) (hM : 0 ≤ M) (i : Fin 3) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ modulus M₂ M i Δ := by
  fin_cases i
  · change 0 ≤ 4*M*√Δ
    positivity
  · change 0 ≤ 6*M₂*√Δ + 4*M^2*Δ
    positivity
  · change 0 ≤ 3*M₂*√Δ
    positivity

/-- The increments of the extended rows. -/
theorem runningRow_append (h : UniformDatum T Λ) (H : RowAssumptions T M₂ M C₀) (i : Fin 3)
    (h0 : 0 ≤ r) (hr : r ≤ r') (hS : r' ≤ S) :
    runningRow T i r' ≤ runningRow T i r + ENNReal.ofReal (modulus M₂ M i (r'-r)) := by
  refine iSup_le fun σ => iSup_le fun θ => iSup_le fun c => ?_
  have hle : ![rayRow T σ θ c r,supremumRow T σ θ c r,shearRow T σ θ c r] i ≤ runningRow T i r :=
    le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le c le_rfl))
  refine le_trans ?_ (add_le_add hle le_rfl)
  fin_cases i
  exacts [rayRow_append H h0 hr hS,supremumRow_append h H h0 hr hS,shearRow_append h H h0 hr hS]

/-- The initial values are finite. -/
theorem runningRow_initial (H : RowAssumptions T M₂ M C₀) (i : Fin 3) : runningRow T i 0 < ⊤ := by
  have h0 := zero_time T
  fin_cases i
  · exact (runningRow_zero T).1.trans_lt ENNReal.zero_lt_top
  · refine lt_of_le_of_lt (b := C₀ + C₀ + (C₀ + C₀) + ENNReal.ofReal M + ENNReal.ofReal M) ?_
      (by have := H.finite; finiteness)
    refine (runningRow_cap T).trans_le (iSup_le fun σ => iSup_le fun θ => iSup_le fun c => ?_)
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := H.caps σ θ c
    exact add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄))
      (iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal (H.lengths σ θ 0 h0 x).2.1))
        (iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal (H.lengths σ θ 0 h0 x).2.2)
  · exact (runningRow_zero T).2.trans_lt ENNReal.zero_lt_top

/-- A nondecreasing function with a continuous modulus of its increments is continuous. -/
theorem continuousOn_modulus {X w : ℝ → ℝ} (hX : MonotoneOn X (Icc 0 S)) (hw : Continuous w)
    (h0 : w 0 = 0) (h : ∀ r ∈ Icc 0 S, ∀ r' ∈ Icc r S, X r' - X r ≤ w (r'-r)) :
    ContinuousOn X (Icc 0 S) := by
  intro r hr
  have key : ∀ s ∈ Icc 0 S, ‖X s - X r‖ ≤ w |s-r| := by
    intro s hs
    rcases le_total r s with h₁ | h₁
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr (hX hr hs h₁)),abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact h r hr s ⟨h₁,hs.2⟩
    · rw [norm_sub_rev,abs_sub_comm,Real.norm_of_nonneg (sub_nonneg.mpr (hX hs hr h₁)),
        abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact h s hs r ⟨h₁,hr.2⟩
  have ht : Tendsto (fun s => w |s-r|) (𝓝[Icc 0 S] r) (𝓝 0) := by
    have hc : Continuous fun s => w |s-r| := by fun_prop
    exact (hc.tendsto' r 0 (by simp [h0])).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with s hs using key s hs

end RowContinuity

/-- The conclusions of `st:fd152-4:row-continuity` for the running rows on `[0,S]`. The increments
use the finite real values. -/
structure RowConclusions (T : TransportedDatum S) (M₂ M : ℝ) : Prop where
  finite : ∀ i, ∀ r ∈ Icc 0 S, runningRow T i r < ⊤
  monotone : ∀ i, Monotone (runningRow T i)
  continuous : ∀ i, ContinuousOn (runningRow T i) (Icc 0 S)
  continuous_real : ∀ i, ContinuousOn (fun r => (runningRow T i r).toReal) (Icc 0 S)
  increments : ∀ r ∈ Icc 0 S, ∀ r' ∈ Icc r S,
    (runningRow T 0 r').toReal - (runningRow T 0 r).toReal ≤ 4*M*√(r'-r) ∧
      (runningRow T 1 r').toReal - (runningRow T 1 r).toReal ≤ 6*M₂*√(r'-r) + 4*M^2*(r'-r) ∧
        (runningRow T 2 r').toReal - (runningRow T 2 r).toReal ≤ 3*M₂*√(r'-r)

/-- **Lemma** `st:fd152-4:row-continuity`. The running rows are finite, nondecreasing and continuous
with the stated increments. On any ray with `b ≤ 2` over `[0,r]` the increments of `τ` and `b` from
time zero are at most `(X+Y)²` and `2Y`, where `X` and `Y` are the norms of `χ` and `d` in
`L²([0,r],dt)` along the ray. -/
theorem row_continuity {T : TransportedDatum S} (h : UniformDatum T Λ) {M₂ M : ℝ} {C₀ : ℝ≥0∞}
    (H : RowAssumptions T M₂ M C₀) : RowConclusions T M₂ M ∧
      ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (γ : ℝ → Space), IsRay T σ θ c γ → ∀ r ∈ Icc 0 S,
        (∀ t ∈ Icc 0 r, T.b σ (t,γ t) θ ≤ 2) → ∀ X Y : ℝ≥0∞,
          X = eLpNorm (fun s => fieldLength T σ θ (chiField T σ θ) (s,γ s)) 2
            (volume.restrict (Icc 0 r)) →
          Y = eLpNorm (fun s => fieldLength T σ θ (defectField T σ θ) (s,γ s)) 2
            (volume.restrict (Icc 0 r)) → ∀ t ∈ Icc 0 r,
          ENNReal.ofReal |tau (T.phase σ) (t,γ t) θ - tau (T.phase σ) (0,γ 0) θ| ≤ (X+Y)^2 ∧
            ENNReal.ofReal |T.b σ (t,γ t) θ - T.b σ (0,γ 0) θ| ≤ 2*Y := by
  have hM : 0 ≤ M := zero_le_one.trans H.one
  have hfin : ∀ i, ∀ r ∈ Icc 0 S, runningRow T i r < ⊤ := fun i r hr =>
    (RowContinuity.runningRow_append h H i le_rfl hr.1 hr.2).trans_lt
      (ENNReal.add_lt_top.mpr ⟨RowContinuity.runningRow_initial H i,ENNReal.ofReal_lt_top⟩)
  have hinc : ∀ i, ∀ r ∈ Icc 0 S, ∀ r' ∈ Icc r S,
      (runningRow T i r').toReal - (runningRow T i r).toReal ≤
        RowContinuity.modulus M₂ M i (r'-r) := by
    intro i r hr r' hr'
    have h₁ := RowContinuity.runningRow_append h H i hr.1 hr'.1 hr'.2
    have h₂ := RowContinuity.modulus_nonneg H.nonneg hM i (sub_nonneg.mpr hr'.1)
    have h₃ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hfin i r hr).ne,
      ENNReal.ofReal_ne_top⟩) h₁
    rw [ENNReal.toReal_add (hfin i r hr).ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h₂] at h₃
    linarith
  have hmono : ∀ i, Monotone (runningRow T i) := runningRow_mono T
  have hreal : ∀ i, ContinuousOn (fun r => (runningRow T i r).toReal) (Icc 0 S) := fun i =>
    RowContinuity.continuousOn_modulus
      (fun r _ r' hr' hle => ENNReal.toReal_mono (hfin i r' hr').ne (hmono i hle))
      (RowContinuity.modulus_continuous M₂ M i).1 (RowContinuity.modulus_continuous M₂ M i).2
      (hinc i)
  refine ⟨⟨hfin,hmono,fun i => ?_,hreal,fun r hr r' hr' =>
    ⟨hinc 0 r hr r' hr',hinc 1 r hr r' hr',hinc 2 r hr r' hr'⟩⟩,?_⟩
  · exact (ENNReal.continuous_ofReal.comp_continuousOn (hreal i)).congr fun r hr =>
      (ENNReal.ofReal_toReal (hfin i r hr).ne).symm
  · rintro σ θ c γ hγ r hr hb _ _ rfl rfl t ht
    exact RowContinuity.ray_increments h hγ hr.2 hb ht

/-- The bounds of `st:a28-optical-prefix:tails` and finite cap norms give the assumptions, with
`M₂ = K` and `M = max 1 K`. -/
theorem TailBounds.rowAssumptions {T : TransportedDatum S} {K : ℝ} (B : TailBounds T K) {C₀ : ℝ≥0∞}
    (hC : C₀ < ⊤) (hcaps : ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
      (capNorm T σ θ c 2 (chiField T σ θ) ≤ C₀ ∧ capNorm T σ θ c 4 (chiField T σ θ) ≤ C₀) ∧
        capNorm T σ θ c 2 (zetaField T σ θ) ≤ C₀ ∧ capNorm T σ θ c 4 (zetaField T σ θ) ≤ C₀) :
    RowAssumptions T K (max 1 K) C₀ where
  nonneg := by
    obtain ⟨θ⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    exact (abs_nonneg _).trans (B.pointwise NormalData.minus θ 0 (zero_time T) 0).2
  one := le_max_left _ _
  finite := hC
  slices := B.slices
  lengths σ θ t ht x := by
    obtain ⟨h₁,h₂⟩ := B.pointwise σ θ t ht x
    have hK : K ≤ max 1 K := le_max_right _ _
    refine ⟨fun i => ?_,?_,h₂.trans hK⟩
    · fin_cases i
      · exact (h₁ ⟨2,T.chi σ⟩ (List.mem_append_left _ (.head _))).trans hK
      · exact (h₁ _ (List.mem_append_right _ (.head _))).trans hK
      · exact (h₁ _ (List.mem_append_right _ (.tail _ (.head _)))).trans hK
      · exact (h₁ ⟨1,T.zeta σ⟩ (List.mem_append_left _ (.tail _ (.head _)))).trans hK
    · have h₃ := h₁ _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
      exact ((size_scalar (T := T) (σ := σ) (θ := θ) (p := (t,x)) _).symm.trans_le h₃).trans hK
  caps := hcaps

end Curvature.Strategy.Provisional
