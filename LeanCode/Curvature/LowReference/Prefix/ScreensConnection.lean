import Curvature.Connection.Temporal.PotentialSizes
import Curvature.LowReference.Prefix.Faces
import Curvature.LowReference.Prefix.Remainder
import Curvature.LowReference.Prefix.ScreensHessian

/-!
# Section derivatives of the connection on the signed faces

For `st:fd180-2:screens`. The connection is `A = curl B + E₀`. On a level of `u_σ` the section
derivatives of the curl are combinations of entries of `∇_P dB`, and the section derivative of the
remainder is at most `|dE₀|`, whose norm in `L²(H)` follows from the critical trace estimate.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open ProductSlab (gradLen)
open Strategy (Pair)
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {L : Low p} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

theorem Record.remainder_smooth (a : Fin 3 × Pair) :
    ContDiffOn ℝ ∞ (N.remainder a) (slab N.S) :=
  (N.datum.framed.pairs_smooth a).sub
    (curlArray_smooth (N.datum.framed.d_smooth N.potential_labels) a)

/-- The section derivative of an entry of the remainder on a level, by the trace of `dE₀`. -/
theorem WaveRecord.screen_remainder {w : WaveChoices L} (H : WaveRecord w N) {y : ℝ≥0∞}
    (h₂ : ∀ t ∈ Icc 0 N.S, N.datum.framed.leafSize t 2 (N.datum.framed.d N.remainder) ≤ y)
    (h₁ : ∀ t ∈ Icc 0 N.S, N.datum.framed.leafSize t (3/2)
      (N.datum.framed.d (N.datum.framed.d N.remainder)) ≤ y)
    {σ : Sign} {θ : Sphere} {v : ℝ} (hl : ∃ q : N.datum.geometry.times × Space,
      N.datum.geometry.phases.phase σ θ (incl q) = v) (a : Fin 3 × Pair) :
    let F := N.datum.geometry.levelFace σ θ v hl
    F.norm 2 (F.screen (N.remainder a ∘ incl)) ≤
      ENNReal.ofReal (Recovery.traceNumber 2) * (y + y) := by
  intro F
  let G := N.datum.geometry
  have hu : ContDiffOn ℝ ∞ (N.remainder a) (slab N.S) := N.remainder_smooth a
  have hg : gradLen (G.labelled.setting G.labelled.full) (N.remainder a ∘ incl) =
      len (N.datum.framed.ds (N.remainder a)) ∘ incl :=
    (G.labelled_pulled.gradLen_map (Framed.setting_smooth (B := N.datum.framed) hu)).trans
      (funext fun q => Framed.setting_gradLen (hm := G.maximal) hu (G.labelled.into _ q))
  have ht := Strategy.Provisional.PhasePair.face_square (H.fixed σ) G.maximal
    (N.datum.framed.d_smooth N.remainder_smooth) θ v h₂ h₁
  refine le_trans ?_ ht
  refine le_trans ?_ (G.levelFace_norm σ θ v hl 2
    fun q => len (N.datum.framed.d N.remainder) (incl q)).ge
  refine eLpNorm_mono_real fun q => ?_
  rw [Real.norm_of_nonneg (F.screen_nonneg q _)]
  refine (F.screen_le q _).trans ((congrFun hg q).trans_le ?_)
  exact partial_le (N.datum.framed.d N.remainder) (incl q) a

/-- The section derivatives of the connection on a level, by the norms Y of the entries of the
potential and by the slice norms of `dE₀` and `d²E₀`. -/
theorem WaveRecord.screen_pairs {w : WaveChoices L} (H : WaveRecord w N) {y z : ℝ≥0∞}
    (hy : ∀ a, N.datum.geometry.labelled.Y N.datum.geometry.labelled.full
      (N.potentials a ∘ incl) ≤ y)
    (h₂ : ∀ t ∈ Icc 0 N.S, N.datum.framed.leafSize t 2 (N.datum.framed.d N.remainder) ≤ z)
    (h₁ : ∀ t ∈ Icc 0 N.S, N.datum.framed.leafSize t (3/2)
      (N.datum.framed.d (N.datum.framed.d N.remainder)) ≤ z) (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (N.phases.screen σ θ N.datum.framed.pairs) 2 (N.phases.face σ θ v) ≤
      18 * (ENNReal.ofReal (Recovery.traceNumber 2) * (z + z) + 9 * y) := by
  let G := N.datum.geometry
  have hs (a : Fin 3 × Pair) : ContDiffOn ℝ ∞ (N.potentials a) (slab N.S) := N.potential_labels a
  refine (G.screen_entries N.datum.framed.pairs_smooth fun hl a => ?_).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ (ENNReal.ofReal (Recovery.traceNumber 2) * (z + z) +
      9 * y) fun a _ => le_rfl).trans_eq ?_)
  · let F := G.levelFace σ θ v hl
    let e (k : Option (Fin 3 × Fin 3)) : ℝ := k.elim 1 fun k => epsilon a.1 k.1 k.2
    let f (k : Option (Fin 3 × Fin 3)) : G.labelled.full.J × Space → ℝ :=
      k.elim (N.remainder a ∘ incl) fun k => N.datum.framed.ds (N.potentials (k.2,a.2)) k.1 ∘ incl
    have hf : (N.datum.framed.pairs a ∘ incl : G.labelled.full.J × Space → ℝ) =
        ∑ k, e k • f k := by
      funext q
      rw [Fintype.sum_option,Fintype.sum_prod_type,Pi.add_apply,Finset.sum_apply]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change N.datum.framed.pairs a (incl q) = 1 * N.remainder a (incl q) +
        curlArray (N.datum.framed.d N.potentials) a (incl q)
      rw [one_mul]
      exact (sub_add_cancel _ _).symm
    have hc (k : Option (Fin 3 × Fin 3)) : ENNReal.ofReal |e k| ≤ 1 := by
      refine ENNReal.ofReal_le_one.mpr ?_
      cases k with
      | none => exact abs_one.le
      | some k => exact Connection.Temporal.epsilon_abs _ _ _
    have hS (k : Option (Fin 3 × Fin 3)) : SmoothScalar model (f k) := by
      cases k with
      | none => exact Framed.setting_smooth (B := N.datum.framed) (N.remainder_smooth a)
      | some k =>
        exact Framed.setting_smooth (B := N.datum.framed)
          (N.datum.framed.ds_smooth (hs (k.2,a.2)) k.1)
    rw [hf]
    refine (F.screen_sum e hS).trans ?_
    rw [Fintype.sum_option]
    refine add_le_add ((mul_le_mul_left (hc none) _).trans ?_) ?_
    · rw [one_mul]
      exact H.screen_remainder h₂ h₁ hl a
    · refine (Finset.sum_le_card_nsmul Finset.univ _ y fun k _ => ?_).trans_eq ?_
      · refine (mul_le_mul_left (hc (some k)) _).trans ?_
        rw [one_mul]
        exact G.screen_second (hs (k.2,a.2)) (hy (k.2,a.2)) hl k.1
      · rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
        norm_num
  · have hc : Fintype.card (Fin 3 × Pair) = 18 := by decide
    rw [Finset.card_univ,hc,nsmul_eq_mul]
    rfl

end Curvature.NormalRecord
