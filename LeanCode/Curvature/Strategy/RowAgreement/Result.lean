import Curvature.Strategy.RowAgreement.Cap
import Curvature.Strategy.Selected.Phases
import Curvature.Strategy.Selected.Normal

/-!
# Agreement of the three running rows

Lemma `depth:row-agreement`. Two selected data with the same clock, slice metrics, lapses, signed
phases and initial second form on a common prefix `[0,r]` in the normal coordinates have the same
three running rows on `[0,r]`. The prefix may consist only of time zero, then nothing is assumed on
the lapses. The bounds `Q⁻¹I ≤ g ≤ QI` and `0 < n ≤ 1` hold for every selected datum, with
`Q = 2e^{2d_*}`, so they are no hypotheses of the lemma for selected data. The same is proved for
transported data and for the geometries of the provisional prefixes with these bounds, where the two
constants may differ. Only the lower bound of the metric and `n ≤ 1` are used. The rows do not
depend on the frames.
-/

open Filter Module Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Strategy

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.Lapse (slab)
open Optical.NormalData (Sign)
open Provisional
open RicciCoordinates (form)
open RowAgreement

universe u

namespace RowAgreement

variable {S S' d d' r Q Q' : ℝ}

namespace PrefixAgree

variable {T : TransportedDatum S} {T' : TransportedDatum S'} (h : PrefixAgree T T' r)
include h

/-- Agreement passes to shorter prefixes, also to the single time zero. -/
theorem mono {s : ℝ} (hs : s ∈ Icc 0 r) : PrefixAgree T T' s where
  nonneg := hs.1
  left := hs.2.trans h.left
  right := hs.2.trans h.right
  lapse h₀ t ht := h.lapse (h₀.trans_le hs.2) t ⟨ht.1,ht.2.trans hs.2⟩
  metric t ht := h.metric t ⟨ht.1,ht.2.trans hs.2⟩
  second := h.second
  phase σ t ht := h.phase σ t ⟨ht.1,ht.2.trans hs.2⟩

/-- The running rows of two transported data agree on a common prefix. -/
theorem runningRow_eq (hQ : RayBounds T Q) (hQ' : RayBounds T' Q') {s : ℝ} (hs : s ∈ Icc 0 r)
    (i : Fin 3) : runningRow T i s = runningRow T' i s := by
  rcases hs.1.eq_or_lt with rfl | h₀
  · exact h.runningRow_zero i
  · exact (h.mono hs).runningRow_pos h₀ hQ hQ' i

end PrefixAgree

/-! ### Geometries of provisional prefixes -/

/-- The bounds of the ray velocity follow from the metric comparison and `n ≤ 1`. -/
theorem rayBounds_of_compared (G : Geometry S d) (hQ : Compared G.toFramed Q) :
    RayBounds G.transported Q where
  pos := zero_lt_one.trans_le hQ.one_le
  lapse t ht x := G.lapse (t,x) ⟨ht,mem_univ x⟩
  lower t ht x v := (hQ (t,x) ⟨ht,mem_univ x⟩ v).1

/-- Two geometries with the same lapse, metric and signed phases over `[0,r]`, `r > 0`. -/
theorem agree_of_fields (G : Geometry S d) (G' : Geometry S' d') (h₀ : 0 < r) (hr : r ≤ S)
    (hr' : r ≤ S') (hn : ∀ z ∈ slab r, G.n z = G'.n z) (hg : ∀ z ∈ slab r, G.g z = G'.g z)
    (hu : ∀ (σ : Sign), ∀ z ∈ slab r, ∀ θ : Sphere,
      G.phases.u σ (z.1,z.2,θ) = G'.phases.u σ (z.1,z.2,θ)) :
    PrefixAgree G.transported G'.transported r :=
  .of_pos h₀ hr hr' (fun t ht x => hn (t,x) ⟨ht,mem_univ x⟩)
    (fun t ht => funext fun x => hg (t,x) ⟨ht,mem_univ x⟩)
    fun σ t ht x θ => congrArg (σ.val * ·) (hu σ (t,x) ⟨ht,mem_univ x⟩ θ)

/-- Two geometries with the same metric, second form and signed phases at time zero. -/
theorem agree_of_cap (G : Geometry S d) (G' : Geometry S' d')
    (hg : ∀ x : Space, G.g (0,x) = G'.g (0,x))
    (hk : ∀ x : Space, G.product.k (0,x) = G'.product.k (0,x))
    (hu : ∀ (σ : Sign) (x : Space) (θ : Sphere),
      G.phases.u σ (0,x,θ) = G'.phases.u σ (0,x,θ)) :
    PrefixAgree G.transported G'.transported 0 where
  nonneg := le_rfl
  left := G.length.le
  right := G'.length.le
  lapse h := (lt_irrefl _ h).elim
  metric t ht := by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact funext hg
  second := hk
  phase σ t ht x θ := by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact congrArg (σ.val * ·) (hu σ x θ)

/-- The running rows of two geometries agree on a common prefix. -/
theorem geometry_rows (G : Geometry S d) (G' : Geometry S' d') (hQ : Compared G.toFramed Q)
    (hQ' : Compared G'.toFramed Q') (h : PrefixAgree G.transported G'.transported r) {s : ℝ}
    (hs : s ∈ Icc 0 r) (i : Fin 3) :
    runningRow G.transported i s = runningRow G'.transported i s :=
  h.runningRow_eq (rayBounds_of_compared G hQ) (rayBounds_of_compared G' hQ') hs i

end RowAgreement

/-! ### Selected data -/

namespace Selected

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P P' : Choices p} {q q' : Numbers}

/-- **Lemma** `depth:row-agreement`. The three running rows of two selected data agree on a common
prefix `[0,r]`, `r ≥ 0`. -/
theorem row_agreement (Y : Datum.{u} P q) (Y' : Datum.{u} P' q') {r : ℝ}
    (h : PrefixAgree Y.geometry.transported Y'.geometry.transported r) :
    ∀ s ∈ Icc 0 r, ∀ i : Fin 3,
      runningRow Y.geometry.transported i s = runningRow Y'.geometry.transported i s :=
  fun _ hs i => geometry_rows Y.geometry Y'.geometry Y.compared Y'.compared h hs i

private theorem seed_congr {D D' : Initial.Annulus.CutoffInput p} (h : D = D')
    (hs : D.d.η.toReal ≤ P.threshold) (hs' : D'.d.η.toReal ≤ P.threshold) :
    P.U D hs = P.U D' hs' := by
  subst h
  rfl

private theorem input_congr {Y Y' : Datum.{u} P q} (hD : Y.D = Y'.D) (hs : Y.s = Y'.s) :
    Y.input = Y'.input := by rw [Datum.input,Datum.input,hD,hs]

private theorem cap_metric (Y Y' : Datum.{u} P q) (hi : Y.input = Y'.input) (x : Space) :
    Y.framed.g (0,x) = Y'.framed.g (0,x) := by
  rw [(Y.cap_fields x).1,(Y'.cap_fields x).1,hi]

private theorem cap_second (Y Y' : Datum.{u} P q) (hi : Y.input = Y'.input) (x : Space) :
    Y.framed.product.k (0,x) = Y'.framed.product.k (0,x) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [(Y.cap_fields x).2 v w,(Y'.cap_fields x).2 v w,hi]

private theorem cap_phase (Y Y' : Datum.{u} P q) (hi : Y.input = Y'.input) (σ : Sign) (x : Space)
    (θ : Sphere) : Y.geometry.phases.u σ (0,x,θ) = Y'.geometry.phases.u σ (0,x,θ) := by
  have hU := seed_congr hi Y.threshold Y'.threshold
  obtain ⟨σ,rfl | rfl⟩ := σ
  · refine (Y.initial.incoming x θ).trans (Eq.trans ?_ (Y'.initial.incoming x θ).symm)
    exact congrArg (fun U : Initial.Inversion.Seed => U (x,θ)) hU
  · refine (Y.initial.outgoing x θ).trans (Eq.trans ?_ (Y'.initial.outgoing x θ).symm)
    exact congrArg (fun U : Initial.Inversion.Seed => -U (x,-θ)) hU

/-- Two selected data with the same preparation, cutoff input and sign have the same cap, so their
running rows agree at time zero. -/
theorem cap_agree (Y Y' : Datum.{u} P q) (hD : Y.D = Y'.D) (hs : Y.s = Y'.s) :
    PrefixAgree Y.geometry.transported Y'.geometry.transported 0 :=
  have hi := input_congr hD hs
  agree_of_cap Y.geometry Y'.geometry (cap_metric Y Y' hi) (cap_second Y Y' hi)
    (cap_phase Y Y' hi)

end Selected
end Curvature.Strategy
