import Curvature.Restart.Completed.Distributions
import Curvature.Wave.System.Cone

/-!
# Slice fields on a relative cone

Definition `st:fd160-1:cone-fields`. A field assigns to every time of `[0,l]` a class on the open
slice of the cone, square integrable on compact subsets. The classes on an empty slice form a
single point. Continuity is required in `L²(B)` on all closed cylinders in the cone. A field
represents a distribution on the open interior through the time integral of its slice pairings
with real tests, for real and complex finite dimensional targets.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Topology
noncomputable section

namespace Curvature.Wave.Normal

variable {d : ℕ} {l R c : ℝ} {x₀ : Eucl d}
  {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- The slice `O_q` of the relative cone. -/
def coneSlice (l R c : ℝ) (x₀ : Eucl d) (q : ℝ) : Set (Eucl d) := {x | (q,x) ∈ cone l R c x₀}

theorem coneSlice_eq {q : ℝ} (hq : q ∈ Icc 0 l) : coneSlice l R c x₀ q = ball x₀ (R - c * q) := by
  ext x
  exact mem_cone_iff.trans (and_iff_right hq)

theorem coneSlice_open (q : ℝ) : IsOpen (coneSlice l R c x₀ q) := by
  by_cases hq : q ∈ Icc 0 l
  · rw [coneSlice_eq hq]
    exact isOpen_ball
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun x hx => hq hx.1

/-- The open spacetime interior `O ∩ ((0,l) × ℝᵈ)`. -/
def coneInterior (l R c : ℝ) (x₀ : Eucl d) : Opens (Point d) where
  carrier := cone l R c x₀ ∩ Ioo 0 l ×ˢ univ
  is_open' := by
    have h : cone l R c x₀ ∩ Ioo 0 l ×ˢ univ =
        {p : Point d | ‖p.2 - x₀‖ < R - c * p.1} ∩ Ioo 0 l ×ˢ univ :=
      Set.ext fun p => ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨Ioo_subset_Icc_self h.2.1,h.1⟩,h.2⟩⟩
    rw [h]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_Ioo.prod isOpen_univ)

/-- A continuous local `L²` slice field on the relative cone. -/
structure ConeField (l R c : ℝ) (x₀ : Eucl d) (V : Type*) [NormedAddCommGroup V] where
  /-- The class on the slice at time q. -/
  slice : ∀ q : Icc 0 l, Eucl d →ₘ[volume.restrict (coneSlice l R c x₀ q)] V
  /-- Local square integrability on the open slice. -/
  locally_sq : ∀ (q : Icc 0 l) {K : Set (Eucl d)}, IsCompact K → K ⊆ coneSlice l R c x₀ q →
    MemLp (slice q) 2 (volume.restrict K)
  /-- Norm continuity in `L²(B)` on the closed cylinders `[a,b] × B̄` contained in the cone. -/
  continuous_sq : ∀ (a b : Icc 0 l) (y : Eucl d) (r : ℝ),
    (∀ q ∈ Icc a b, closedBall y r ⊆ coneSlice l R c x₀ q) → ∀ q₀ ∈ Icc a b,
      Tendsto (fun q => eLpNorm (⇑(slice q) - ⇑(slice q₀)) 2 (volume.restrict (ball y r)))
        (𝓝[Icc a b] q₀) (𝓝 0)

namespace ConeField

variable (u : ConeField l R c x₀ V)

@[ext] theorem ext {u v : ConeField l R c x₀ V} (h : ∀ q, u.slice q = v.slice q) : u = v := by
  cases u
  cases v
  congr
  exact funext h

/-- On an empty slice the class is the zero class. -/
theorem slice_empty (q : Icc 0 l) (h : coneSlice l R c x₀ q = ∅) : u.slice q = 0 := by
  have h₀ : volume.restrict (coneSlice l R c x₀ q) = 0 := by rw [h,Measure.restrict_empty]
  exact AEEqFun.ext (ae_iff.mpr (congrArg (fun m : Measure (Eucl d) => m _) h₀))

theorem memLp_ball {a b : Icc 0 l} {y : Eucl d} {r : ℝ}
    (h : ∀ q ∈ Icc a b, closedBall y r ⊆ coneSlice l R c x₀ q) {q : Icc 0 l} (hq : q ∈ Icc a b) :
    MemLp (u.slice q) 2 (volume.restrict (ball y r)) :=
  (u.locally_sq q (isCompact_closedBall y r) (h q hq)).mono_measure
    (Measure.restrict_mono_set _ ball_subset_closedBall)

/-- The restrictions to a closed cylinder form a continuous curve in the Banach space `L²(B)`. -/
theorem continuous_restrict {a b : Icc 0 l} {y : Eucl d} {r : ℝ}
    (h : ∀ q ∈ Icc a b, closedBall y r ⊆ coneSlice l R c x₀ q) :
    Continuous fun q : Icc a b => (u.memLp_ball h q.2).toLp := by
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr ?_
  exact (tendsto_nhdsWithin_iff_subtype q₀.2 _ _).mp (u.continuous_sq a b y r h q₀ q₀.2)

/-- A total representative, extended by zero to all times. -/
def rep (q : ℝ) (x : Eucl d) : V := if h : q ∈ Icc 0 l then u.slice ⟨q,h⟩ x else 0

theorem rep_eq {q : ℝ} (h : q ∈ Icc 0 l) : u.rep q = u.slice ⟨q,h⟩ :=
  funext fun _ => dif_pos h

/-- A field from representatives of its slices. -/
def ofRep (w : ℝ → Eucl d → V)
    (hm : ∀ q ∈ Icc 0 l, AEStronglyMeasurable (w q) (volume.restrict (coneSlice l R c x₀ q)))
    (hs : ∀ q ∈ Icc 0 l, ∀ K, IsCompact K → K ⊆ coneSlice l R c x₀ q →
      MemLp (w q) 2 (volume.restrict K))
    (hc : ∀ a b y r, 0 ≤ a → b ≤ l → (∀ q ∈ Icc a b, closedBall y r ⊆ coneSlice l R c x₀ q) →
      ∀ q₀ ∈ Icc a b, Tendsto (fun q => eLpNorm (w q - w q₀) 2 (volume.restrict (ball y r)))
        (𝓝[Icc a b] q₀) (𝓝 0)) : ConeField l R c x₀ V where
  slice q := AEEqFun.mk (w q) (hm q q.2)
  locally_sq q K hK h := (hs q q.2 K hK h).ae_eq (EventuallyEq.symm
    (ae_mono (Measure.restrict_mono_set _ h) (AEEqFun.coeFn_mk _ (hm q q.2))))
  continuous_sq a b y r h q₀ hq₀ := by
    have hh := hc a b y r a.2.1 b.2.2
      (fun q hq => h ⟨q,a.2.1.trans hq.1,hq.2.trans b.2.2⟩ hq) q₀ hq₀
    have ht : Tendsto (Subtype.val : Icc 0 l → ℝ) (𝓝[Icc a b] q₀) (𝓝[Icc (a:ℝ) b] q₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ hq => hq⟩
    refine (hh.comp ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have he {p : Icc 0 l} (hp : p ∈ Icc a b) := ae_mono (Measure.restrict_mono_set volume
      (ball_subset_closedBall.trans (h p hp))) (AEEqFun.coeFn_mk (w p) (hm p p.2))
    exact eLpNorm_congr_ae (EventuallyEq.symm (EventuallyEq.sub (he hq) (he hq₀)))

variable [NormedSpace ℝ V] [NormedSpace ℝ W]

/-- The pairing of the slice at time q with a function on spacetime. -/
def pairing (ψ : Point d → ℝ) (q : ℝ) : V := ∫ x in coneSlice l R c x₀ q, ψ (q,x) • u.rep q x

/-- The field represents the distribution T on the open interior of the cone. -/
def Represents (T : 𝓓'(coneInterior l R c x₀, V)) : Prop :=
  ∀ ψ : 𝓓(coneInterior l R c x₀, ℝ),
    IntegrableOn (u.pairing ψ) (Ioo 0 l) ∧ T ψ = ∫ q in Ioo 0 l, u.pairing ψ q

/-- Entries of a field. -/
def map (L : V →L[ℝ] W) : ConeField l R c x₀ W where
  slice q := AEEqFun.comp L L.continuous (u.slice q)
  locally_sq q K hK h := (L.comp_memLp' (u.locally_sq q hK h)).ae_eq (EventuallyEq.symm
    ((ae_mono (Measure.restrict_mono_set _ h)) (AEEqFun.coeFn_comp L L.continuous (u.slice q))))
  continuous_sq a b y r h q₀ hq₀ := by
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖)
      (u.continuous_sq a b y r h q₀ hq₀) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    have hm {p : Icc 0 l} (hp : p ∈ Icc a b) := ae_mono (Measure.restrict_mono_set volume
      (ball_subset_closedBall.trans (h p hp))) (AEEqFun.coeFn_comp L L.continuous (u.slice p))
    filter_upwards [hm hq,hm hq₀] with x hx hx₀
    rw [Pi.sub_apply,Pi.sub_apply,hx,hx₀,Function.comp_apply,Function.comp_apply,← map_sub]
    exact L.le_opNorm _

end ConeField
end Curvature.Wave.Normal
