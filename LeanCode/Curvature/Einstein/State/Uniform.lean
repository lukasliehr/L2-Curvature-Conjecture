import Curvature.Einstein.State.Limit
import Curvature.Einstein.State.MixedBounds
import Curvature.Einstein.State.Intersection
import Curvature.Einstein.State.Wave

/-!
# Uniform two-sided evolution with mixed derivative bounds

Lemma 27.49 (`st:a15-wave:iteration`). All orders use one centred
solution with a time chosen from the metric region and order-two
initial bound. The intersection for the metric perturbation has the
sum norm. The Sobolev size of a time jet is the multi-index size.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode toJet)

variable {Λ I₂ T a t : ℝ} {hΛ : 1 ≤ Λ} {p : Parameters hΛ I₂}
    {G₀ v₀ : Domain → E} {G : Field E} {U : Field State}

theorem Curve.mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I J : Set ℝ} {u : Field V} {k : ℕ∞}
    (h : Curve I k u) (hs : J ⊆ I) : Curve J k u :=
  ⟨fun _ ht => h.continuous _ (hs ht),fun m =>
    ⟨h.atOrder m,(h.regular m).mono hs,fun _ ht => h.represents m (hs ht)⟩⟩

theorem Curve.restrict_jet (h : Curve (Icc (-T) T) ⊤ U)
    (ha : 0 < a) (haT : a ≤ T) (j : ℕ) (ht : t ∈ Icc (-a) a) :
    timeJet a j U t = timeJet T j U t := by
  have hsub := Icc_subset_Icc (neg_le_neg haT) haT
  have hi := uniqueDiffOn_Icc (show -T < T by linarith)
  have hi' := uniqueDiffOn_Icc (show -a < a by linarith)
  funext x
  obtain ⟨v,hv⟩ := (Time.contDiffOn_iff_jet hi).mp (h.evaluate x)
  have hw : Time.IsJet (Icc (-a) a) ⊤ (fun s => U s x) v :=
    ⟨hv.base.mono hsub,fun i h' => (hv.continuous i h').mono hsub,
      fun i h' s hs => (hv.derivative i h' s (hsub hs)).mono hsub⟩
  exact (hw.eq_iterated hi' j le_top ht).symm.trans (hv.eq_iterated hi j le_top (hsub ht))

def Parameters.constant (p : Parameters hΛ I₂) (j m : ℕ) :=
  (mixed_bounds (Filled.outer hΛ) p.bound j m).choose * p.high (max 2 (m+j))

theorem Parameters.constant_pos (p : Parameters hΛ I₂) (j m : ℕ) : 0 < p.constant j m :=
  mul_pos (mixed_bounds (Filled.outer hΛ) p.bound j m).choose_spec.1
    (zero_lt_one.trans_le (p.one_le_high _))

structure Uniform (Λ T R : ℝ) (C : ℕ → ℕ → ℝ) (G₀ v₀ : Domain → E)
    (G : Field E) (U : Field State) : Prop where
  solves : Einstein.Solves (openSlab T) reducedSource (metricField G)
  values : MapsTo (metricField G) (openSlab T) (Filled.K Λ)
  reduced : ∀ x ∈ openSlab T, reducedAt (metricField G) x
  data : HasData (openSlab T) (metricField G) (decode ∘ G₀) (decode ∘ v₀)
  state : ∀ x ∈ openSlab T, jet (metricField G) x = toJet (inSpacetime U x)
  intersection : ∀ a ∈ Ioo (0:ℝ) T,
    IntersectionPath (Icc (-a) a) (fun t x => G t x - entryEquiv 4 eta)
  smooth : ∀ a ∈ Ioo (0:ℝ) T, Curve (Icc (-a) a) ⊤ U
  low : ∀ a ∈ Ioo (0:ℝ) T, pathSize (Icc (-a) a) 2 U ≤ R
  high : ∀ a ∈ Ioo (0:ℝ) T, ∀ j m,
    pathSize (Icc (-a) a) m (timeJet a j U) ≤ C j m * size (max 2 (m+j)) (initialState G₀ v₀)

namespace Solution

variable (s : Solution p G₀ (initialState G₀ v₀) G U)
include s

theorem high_on (ha : a ∈ Ioo (0:ℝ) p.T) (j m : ℕ) :
    pathSize (Icc (-a) a) m (timeJet a j U) ≤
      p.constant j m * size (max 2 (m+j)) (initialState G₀ v₀) := by
  refine pathSize_le (nonempty_Icc.mpr (neg_le_self ha.1.le)) fun t ht => ?_
  have hsub := Icc_subset_Icc (neg_le_neg ha.2.le) ha.2.le
  have hc := (mixed_bounds (Filled.outer hΛ) p.bound j m).choose_spec
  have hv := (s.smooth.smooth.size_le_pathSize isCompact_Icc 2 (hsub ht)).trans s.bound
  have H := hc.2 s.smooth s.equation t (hsub ht) hv
  rw [s.smooth.smooth.restrict_jet ha.1 ha.2.le j ht,Parameters.constant,mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_left
    ((s.smooth.smooth.size_le_pathSize isCompact_Icc _ (hsub ht)).trans
      (s.high _ (le_max_left _ _))) hc.1.le)

theorem uniform (h₆ : MemLp (G₀ - fun _ => entryEquiv 4 eta) 6 volume) :
    Uniform Λ p.T p.H p.constant G₀ v₀ G U := by
  refine ⟨s.smooth.metric_solves s.equation,fun _ hx => s.values _ (Ioo_subset_Icc_self hx) _,
    fun _ hx => s.smooth.reduced s.equation hx,s.smooth.metric_data s.initial s.state,
    fun _ hx => s.smooth.metric_jet hx,fun _ ha => ?_,fun _ ha => ?_,
    fun _ ha => ?_,fun _ ha => s.high_on ha⟩
  · exact s.smooth.toStatePath.intersection_restrict (by rwa [s.initial]) ha.2
  · exact s.smooth.smooth.mono (Icc_subset_Icc (neg_le_neg ha.2.le) ha.2.le)
  · refine pathSize_le (nonempty_Icc.mpr (neg_le_self ha.1.le)) fun _ ht => ?_
    exact (s.smooth.smooth.size_le_pathSize isCompact_Icc 2
      (Icc_subset_Icc (neg_le_neg ha.2.le) ha.2.le ht)).trans s.bound

end Solution

theorem uniform_iteration (hΛ : 1 ≤ Λ) (hI : 0 ≤ I₂) :
    ∃ (T R : ℝ) (C : ℕ → ℕ → ℝ), 0 < T ∧ T ≤ 1 ∧ 1 ≤ R ∧ (∀ j m, 0 < C j m) ∧
    ∀ G₀ v₀ : Domain → E, ContDiff ℝ ∞ G₀ → ContDiff ℝ ∞ v₀ →
      (∀ x, decode (G₀ x) ∈ Filled.C Λ) → MemLp (G₀ - fun _ => entryEquiv 4 eta) 6 volume →
      AllOrders (initialState G₀ v₀) → size 2 (initialState G₀ v₀) ≤ I₂ →
      ∃ (G : Field E) (U : Field State), Uniform Λ T R C G₀ v₀ G U := by
  obtain ⟨p⟩ := parameters hΛ hI
  refine ⟨p.T,p.H,p.constant,p.positive,p.cap,p.bound,p.constant_pos,?_⟩
  intro G₀ v₀ hg hv hc h₆ hm hb
  let d : Initial hΛ I₂ G₀ (initialState G₀ v₀) :=
    ⟨hg,hc,initialState_smooth hg hv,hm,hb,fun x j => (initialState_space _ _ x j).symm⟩
  obtain ⟨G,U,s,_⟩ := d.limit p
  exact ⟨G,U,s.uniform h₆⟩

end Curvature.Einstein.Iteration
