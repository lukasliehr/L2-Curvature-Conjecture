import Curvature.Initial.Cap.Outer.State

/-!
# Uniform decay of the coefficient inputs

Lemma `st:fd096-3:outer-integrals`. The annulus estimate is available
at every real scale. Take R equal to the point radius in the far
region. Every differentiated metric entry and every entry of the
second form has at least two powers of decay. The compact part
fits the same estimate, with a larger constant.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real ENNReal
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Parabolic.Graph (Field)
open Sobolev (directional axis)
open Angular (Sphere)
open RicciCoordinates (Mat)

def weight {E : Type*} [NormedAddCommGroup E] (x : E) := (1 + ‖x‖^2)⁻¹

theorem weight_pos {E : Type*} [NormedAddCommGroup E] (x : E) : 0 < weight x := by
  unfold weight
  positivity

theorem weight_le {E : Type*} [NormedAddCommGroup E] (x : E) : weight x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem weight_band {x : X} (hx : x ∈ band) : 1 ≤ 4 * weight x := by
  rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [hx.2,norm_nonneg x]

def JetBound (G k : Field) (M : Mat 3) (x : X) (r : ℝ) : Prop :=
  ‖G x - M‖ ≤ r ∧
  (∀ a : List I, 0 < a.length → a.length ≤ 3 →
    ‖directional (a.map axis) G x‖ ≤ r) ∧
  ∀ a : List I, a.length ≤ 2 → ‖directional (a.map axis) k x‖ ≤ r

structure Geometry (G k : Field) (C η : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  second : ContDiff ℝ ∞ k
  admissible : ∀ x, G x ∈ Outer.admissible
  flat : ∀ x ∈ region, JetBound G k 1 x (C*η)
  frozen : ∀ x ∈ region, JetBound G k (G x) x (C*η*weight x)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)
    {G k : Field} {x : X} {r : ℝ}

def Chosen (D : CutoffInput p) (G k : Field) :=
  (G = D.h ∧ k = D.l) ∨ (G = D.g ∧ k = D.k)

theorem Chosen.data {D : CutoffInput p} (h : Chosen D G k) :
    Local.SmoothData G k ∧ ∀ x, G x ∈ admissible := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨physical D,fun x => ⟨Matrix.isHermitian_iff_isSymm.mp
      ((physical D).positive x).isHermitian,(elliptic D x).1⟩⟩
  exact ⟨auxiliary D,fun x => ⟨Matrix.isHermitian_iff_isSymm.mp
    ((auxiliary D).positive x).isHermitian,(elliptic D x).2⟩⟩

theorem Chosen.shell {D : CutoffInput p} (h : Chosen D G k) (hx : x ∈ band)
    (a : List I) (ha : a.length ≤ 3) :
    ‖directional (a.map axis) (fun y => G y - 1) x‖ ≤ overlapCost p 3 * D.d.η.toReal ∧
    ‖directional (a.map axis) k x‖ ≤ overlapCost p 3 * D.d.η.toReal := by
  have he : x ∈ overlap := by
    obtain ⟨h₁,h₂⟩ := hx
    unfold r₀ at h₁
    exact ⟨by linarith,by linarith⟩
  have hb : shellNorm G k 3 ≤ ENNReal.ofReal (overlapCost p 3 * D.d.η.toReal) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact le_self_add.trans (both_shells D 3)
    exact le_add_self.trans (both_shells D 3)
  have hc := mul_nonneg (overlapCost_pos p 3).le (ENNReal.toReal_nonneg (a := D.d.η))
  rw [Annulus.Auxiliary.word_eq (h.data.1.metric.sub contDiff_const),
    Annulus.Auxiliary.word_eq h.data.1.tensor]
  exact ⟨Annulus.Auxiliary.partial_le (le_self_add.trans hb) hc
      ⟨_,Annulus.Auxiliary.order_le a ha⟩ he,
    Annulus.Auxiliary.partial_le (le_add_self.trans hb) hc
      ⟨_,Annulus.Auxiliary.order_le a ha⟩ he⟩

theorem word_ordered (g : Field) (a : List I) (x : X) :
    ‖directional (a.map axis) g x‖ ≤ ‖ordered a.length g x‖ := by
  simpa only [Weighted.directions,List.ofFn_get] using! entry_le g x a.get

theorem Chosen.far {D : CutoffInput p} (h : Chosen D G k) (hx : 3/2 < ‖x‖)
    (a : List I) (ha : a.length ≤ 3) :
    ‖x‖^a.length * (‖directional (a.map axis) (fun y => G y - 1) x‖ +
      ‖x‖ * ‖directional (a.map axis) k x‖) ≤ decayCost p 3 * D.d.η.toReal / (4*‖x‖) := by
  have hr : 1 < ‖x‖ := by linarith
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (mul_le_mul_of_nonneg_left (add_le_add (word_ordered _ _ _)
      (mul_le_mul_of_nonneg_left (word_ordered _ _ _) (norm_nonneg x))) (by positivity)).trans
      (scaled_ordered D hr.le ha le_rfl (by linarith))
  have hg : (fun y => D.g y - 1) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono
      fun _ hy => sub_eq_zero.mpr (D.outer hy.le).1
  have hk : D.k =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono
      fun _ hy => (D.outer hy.le).2
  have hh : directional (a.map axis) (fun _ : X => (0:Mat 3)) x = 0 := by
    cases a with
    | nil => rfl
    | cons i l => exact directional_zero _ _ _ (by simp)
  have hc := decayCost_nonneg p 3
  rw [(Sobolev.directional_congr hg _).eq_of_nhds,(Sobolev.directional_congr hk _).eq_of_nhds,
    hh,norm_zero,mul_zero,add_zero,mul_zero]
  positivity

private theorem scale_bound {R C A : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (ha : R*A ≤ C / (4*R)) : A ≤ C * (1+R^2)⁻¹ := by
  have hR : 0 < R := by linarith
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he := (le_div_iff₀ (by positivity : 0 < 4*R)).mp ha
  rcases le_total A 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans hc
  exact (mul_le_mul_of_nonneg_left (show 1+R^2 ≤ 4*R^2 by nlinarith) h).trans (by
    linarith only [he])

def geometricCost (p : Parameters S) :=
  4 * overlapCost p 3 + decayCost p 3

theorem geometricCost_pos (p : Parameters S) : 0 < geometricCost p :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (overlapCost_pos _ _)) (decayCost_nonneg _ _)

theorem Chosen.decay {D : CutoffInput p} (h : Chosen D G k) (hx : x ∈ region)
    (a : List I) (ha : a.length ≤ 3) :
    ‖directional (a.map axis) (fun y => G y - 1) x‖ ≤
      geometricCost p * D.d.η.toReal ∧
    (0 < a.length → ‖directional (a.map axis) (fun y => G y - 1) x‖ ≤
      geometricCost p * D.d.η.toReal * weight x) ∧
    ‖directional (a.map axis) k x‖ ≤ geometricCost p * D.d.η.toReal * weight x := by
  have ha₀ := overlapCost_pos p 3
  have hb₀ := decayCost_nonneg p 3
  have he : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have hu : 0 ≤ geometricCost p := (geometricCost_pos p).le
  have hl := mul_le_of_le_one_right (mul_nonneg hu he) (weight_le x)
  rcases le_or_gt ‖x‖ (3/2) with hr|hr
  · have hh := h.shell (show x ∈ band from ⟨hx,hr⟩) a ha
    have hs : overlapCost p 3 * D.d.η.toReal ≤ geometricCost p * D.d.η.toReal * weight x := by
      refine (le_mul_of_one_le_right (mul_nonneg ha₀.le he) (weight_band ⟨hx,hr⟩)).trans ?_
      unfold geometricCost
      nlinarith only [mul_nonneg (mul_nonneg hb₀ he) (weight_pos x).le]
    exact ⟨hh.1.trans (hs.trans hl),fun _ => hh.1.trans hs,hh.2.trans hs⟩
  have hR : 1 ≤ ‖x‖ := by linarith
  have hh := h.far hr a ha
  have hp : 1 ≤ ‖x‖^a.length := one_le_pow₀ hR
  have hb : decayCost p 3 * D.d.η.toReal ≤ geometricCost p * D.d.η.toReal :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he
  have h₁ := (le_mul_of_one_le_left (by positivity) hp).trans hh
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4 * ‖x‖)).mp hh
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans (h₁.trans
    ((div_le_self (mul_nonneg hb₀ he) (by linarith)).trans hb)),fun hn => ?_,?_⟩
  · apply scale_bound hR (mul_nonneg hu he)
    have hpow : ‖x‖ ≤ ‖x‖^a.length := le_self_pow₀ hR hn.ne'
    refine le_trans ?_ (hh.trans (div_le_div_of_nonneg_right hb (by positivity)))
    exact mul_le_mul hpow (le_add_of_nonneg_right (by positivity)) (norm_nonneg _) (by positivity)
  · exact scale_bound hR (mul_nonneg hu he)
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (h₁.trans
        (div_le_div_of_nonneg_right hb (by positivity))))

end Curvature.Initial.Cap.Outer
