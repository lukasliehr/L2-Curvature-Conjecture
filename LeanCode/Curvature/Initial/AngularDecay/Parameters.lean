import Curvature.Initial.AngularDecay.Curve
import Curvature.Initial.Continuity.Parameters.Fourier

/-!
# From a parameter chart to the angular curve

Only the weighted pointwise bounds on the mixed derivatives
at one parameter are used. The Fourier part of the selected
parameter estimates is unnecessary for this restriction.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Curve
open Parabolic.Pointwise (Point strip)
open Sobolev (directional)
open Matrix

variable {J : Set ℝ} {Λ : Set Plane} {τ : ℝ → Plane}
    {r : Domain → ℝ} {a : Plane} {f : Space → ℝ}

theorem weight_of_bounds (ho : IsOpen Λ) (ha : a ∈ Λ)
    (hs : ContDiffOn ℝ ∞ r (strip (-2) 2 Λ)) (hw : Continuity.Parameters.Bounds Λ 2 r) :
    Weight Λ a r := by
  have hh : Λ ×ˢ interior ⊆ strip (-2) 2 Λ := prod_mono Subset.rfl interior_sub
  have hu : UniqueDiffOn ℝ (strip (-2) 2 Λ) :=
    ho.uniqueDiffOn.prod ((uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2)).prod uniqueDiffOn_univ)
  refine ⟨hs.mono hh,fun l m => ?_⟩
  let α : Sobolev.MultiIndex l.length := fun _ => 1
  obtain ⟨C,hC,hb⟩ := (hw {a} isCompact_singleton (singleton_subset_iff.mpr ha)
    l.get α m (by positivity) 0).1
  have he : (Mixed.word α).map l.get = l := by
    have hh' : Mixed.word α = List.finRange l.length := by
      simp [Mixed.word,α]
    rw [hh',← List.ofFn_eq_map,List.ofFn_get]
  refine ⟨C,hC,fun z hz => ?_⟩
  have hm : (a,z) ∈ _root_.interior (strip (-2) 2 Λ) :=
    interior_maximal hh (ho.prod interior_open) ⟨ha,hz⟩
  have ht := hb (a,z) ⟨mem_singleton _,interior_sub hz⟩
  change power m z.2 * ‖Mixed.derivsWithin l.get α r (strip (-2) 2 Λ) (a,z)‖ ≤ C at ht
  rw [Mixed.derivsWithin_eq _ _ hu hs hm,Mixed.derivs,he] at ht
  rw [power,Real.rpow_neg (Parabolic.Continuation.Weight.pos _).le,← div_eq_mul_inv]
  exact (le_div_iff₀' (power_pos _ _)).mpr ht

theorem restrict (h : Data J Λ τ) (hr : Weight Λ (τ 0) r)
    (n m : ℕ) (v : Fin n → Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ interior,
      ‖iteratedFDeriv ℝ n (r ∘ change τ) (atZero z) v‖ ≤ C * power (-(m:ℝ)) z.2 := by
  have he : Expression J Λ τ (r ∘ change τ) :=
    (Expression.term (τ := τ) (contDiffOn_const (c := (1:ℝ))) hr).congr
      (fun _ _ => (one_mul _).symm)
  obtain ⟨C,hC,hb⟩ := (he.ordered h (List.ofFn v)).weight h m
  refine ⟨C,hC,fun z hz => ?_⟩
  have hj := Sobolev.directional_eq_iteratedFDeriv (h.open_J.prod interior_open)
    ((he.smooth h).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))
    le_rfl v (show atZero z ∈ J ×ˢ interior from ⟨h.zero,hz⟩)
  exact (congrArg norm hj).symm.trans_le (hb _ hz)

def chart (h : Data J Λ τ) (hr : Weight Λ (τ 0) r) (Q : Plane → Mat 3)
    (hq : ContDiffOn ℝ ∞ Q Λ) (ho : ∀ l ∈ Λ, (Q l)ᵀ * Q l = 1)
    (hl : ∀ t ∈ J, euclideanOperator (Q (τ t)) (axis 2) = (d.arc t).val)
    (hi : ∀ t ∈ J, ∀ z ∈ interior,
      let x := euclideanOperator (Q (τ t)) (Parabolic.Graph.point z.2 (z.1 + r (τ t,z)))
      x ∈ F.S (d.arc t) ∧ F.u (x,d.arc t) = z.1) :
    ArcChart F w d where
  J := J
  op := h.open_J
  zero := h.zero
  Q := Q ∘ τ
  f p := p.2.1 + r (change τ p)
  rotation := hq.comp h.smooth h.maps
  orthogonal t ht := ho _ (h.maps ht)
  last := hl
  smooth := contDiffOn_snd.fst.add (hr.smooth.comp (smooth_change h)
    fun _ hp => ⟨h.maps hp.1,hp.2⟩)
  inverse p hp := hi p.1 hp.1 p.2 hp.2
  jets n m v := by
    simp only [add_sub_cancel_left]
    exact restrict h hr n m v

end Curve
end Curvature.Initial.AngularDecay
