import Curvature.Registration.CapStart.Inverse
import Curvature.Registration.CapStart.Terminal
import Curvature.Registration.CapStart.Tilt

/-!
# Registration near an isometric terminal cap

Part 6, `st:fm034-2:cap-start`. Write Z for the reference coordinates
of the given isometry. The open leaf patch can be the intersection of
its domain with the leaf interior of the terminal data set. The result
first applies to the whole patch, then gives a common smooth inverse
around any compact subset on which the coordinate map is injective.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model ClockChart)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,Model)


namespace Physical

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y Z : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X}
    {ν : Einstein.X → Einstein.X} {U₁ V : Set Einstein.X} {W K : Set M}
    (P : Physical I g J t F 0 T γ)

variable {A : Einstein.X → Einstein.X}
    {B : Einstein.X → Einstein.X →L[ℝ] Einstein.X →L[ℝ] Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}

theorem cap_start (hs : P.Smooth) {s : J} (hsT : s.val = T)
    {D : Set (Leaf J t s)} (hd : IsOpen D) (hw : ∀ q ∈ D, q.val ∈ W)
    (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V) (he : EqOn B (Chart.christoffel G) U₁)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (ha : ∃ C : ℝ, ∀ y, ‖A y‖ ≤ C) (hb : ∃ C : ℝ, ∀ y, ‖B y‖ ≤ C)
    (hfix : ∀ y ∈ U₁, ∀ w, G y w w = -1 → G y w (ν y) ≤ 0 → -G y w (ν y) ≤ 5 → A w = w)
    (hν : ContinuousOn ν U₁)
    (hline : ∀ x : N, ∀ u ∈ Ico 0 T, ∀ r ∈ Icc u T,
      Scalar.LineAt P.space.slab.metric.toSmoothMetric t (fun τ => F (τ,x))
        (fun τ => Y (F (τ,x))) (fun τ => L (F (τ,x))) A B (Icc u T) r)
    (hy : ContMDiff I D₄ ∞ Y) {Y₀ Y₁ : Leaf J t s → Einstein.X}
    (htrace : ∀ q : Leaf J t s, Y q.val = Y₀ q ∧ pushedNormal I g t Y q.val = Y₁ q ∧
      mvfderiv I Y q.val = L q.val)
    (hz : ∀ p ∈ W, Identification.SmoothAt I Z p)
    (hr : R1 I g t Z G ν U₁ W)
    (hagree : ∀ q ∈ D, Z q.val = Y₀ q ∧ pushedNormal I g t Z q.val = Y₁ q ∧
      Y₁ q = ν (Z q.val)) :
    ∃ O : Set M, O ⊆ W ∧ (∀ q ∈ D, q.val ∈ O) ∧ R1 I g t Y G ν U₁ O ∧
      EqOn Y Z O ∧ ∀ p ∈ O, mvfderiv I Y p = L p := by
  have ht (q) (hq : q ∈ D) := (hagree q hq).1.trans (htrace q).1.symm
  have hn (q) (hq : q ∈ D) := (hagree q hq).2.1.trans (htrace q).2.1.symm
  let R (p : M) := Z p = Y p ∧ mvfderiv I Z p = L p
  have hinit (q) (hq : q ∈ D) : R q.val :=
    ⟨ht q hq,(P.terminal_differential hd hy (fun q hq => (hz _ (hw q hq)).differentiable)
      ht hn hq).trans (htrace q).2.2⟩
  let U := W ∩ tilt I g t Z G ν ⁻¹' Ioo 0 5
  have hU : IsOpen U := (P.tilt_continuous hG.smooth.continuousOn hV hν hz
    (fun p hp => (hr.atPoint p hp).mem)).isOpen_inter_preimage hr.openSet isOpen_Ioo
  have hmem (q) (hq : q ∈ D) : q.val ∈ U := by
    refine ⟨hw q hq,?_⟩
    have H := (hr.atPoint q.val (hw q hq)).metric (normal I g t q.val) (normal I g t q.val)
    rw [P.space.slab.unit] at H
    change -G (Z q.val) (pushedNormal I g t Z q.val) (ν (Z q.val)) ∈ Ioo (0 : ℝ) 5
    rw [← (hagree q hq).2.2,← (hagree q hq).2.1,pushedNormal,← H]
    norm_num
  have hprop (x : N) (hx : P.slice s x ∈ D) (u : ℝ) (hu : u ∈ Ico 0 T)
      (hpath : ∀ r ∈ Icc u T, F (r,x) ∈ U) : R (F (u,x)) := by
    have hi : Icc u T ⊆ J.carrier := by rw [P.interval]; exact Icc_subset_Icc hu.1 le_rfl
    have ht' : R (F (T,x)) := by rw [← hsT]; exact hinit _ hx
    apply Identification.identify_pair P hs hG hV he hA hB ha hb hfix hu.2 hi (hline x u hu)
      (fun r hr => hz _ (hpath r hr).1) _ _ _ ht'.1 ht'.2 u (left_mem_Icc.mpr hu.2.le)
    · intro r hr'
      exact ⟨(hr.atPoint _ (hpath r (Ioo_subset_Icc_self hr')).1).mem,
        (hr.openSet.eventually_mem (hpath r (Ioo_subset_Icc_self hr')).1).mono
          fun p hp => (hr.atPoint p hp).metric⟩
    · intro r hr'
      exact (neg_pos.mp (hpath r (Ioo_subset_Icc_self hr')).2.1).le
    · intro r hr'
      exact (hpath r (Ioo_subset_Icc_self hr')).2.2.le
  obtain ⟨O,ho,hsu,hdO,hp⟩ := P.terminal_neighborhood hsT hd hU hmem hinit hprop
  have hO : O ⊆ W := hsu.trans inter_subset_left
  have heq : EqOn Y Z O := fun p h => (hp p h).1.symm
  refine ⟨O,hO,hdO,hr.congr ho hO heq,heq,fun p h => ?_⟩
  have he' : mvfderiv I Y p = mvfderiv I Z p :=
    (heq.eventuallyEq_of_mem (ho.mem_nhds h)).mfderiv_eq (I := I) (I' := D₄)
  exact he'.trans (hp p h).2

/-- A single inverse on the relative image. In particular it acts on
one common product neighborhood of the prescribed spatial set. -/
theorem cap_start_inverse (hs : P.Smooth) (hy : ContMDiff I D₄ ∞ Y)
    (he : HasChartExtensions I D₄ Y) (h₀ : FutureAxis G ν U₁) (hr : R1 I g t Y G ν U₁ W)
    (hk : IsCompact K) (hn : K.Nonempty) (hkw : K ⊆ W)
    (hi : InjOn (coordinates t Y) K) {L₀ : Set X} (hm : coordinates t Y '' K = {T} ×ˢ L₀) :
    ∃ (p : M) (c : ClockChart I J t p), p ∈ K ∧ ⇑c.e = coordinates t Y ∧
      K ⊆ c.e.source ∧ c.e.source ⊆ W ∧ ∃ δ : ℝ, 0 < δ ∧
        (Icc 0 T ∩ Ioo (T-δ) (T+δ)) ×ˢ L₀ ⊆ c.e.target := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨c,hc,hkc,hcw⟩ := P.registration_chart hs hy he h₀ hr hk hkw hi hp
  have hL : IsCompact L₀ := by
    have H := (hk.image (coordinates_smooth hs.1.clock hy).continuous).image continuous_snd
    rwa [hm,Set.snd_image_prod (singleton_nonempty T)] at H
  have hsub : {T} ×ˢ L₀ ⊆ c.W := by
    rw [← hm,← hc]
    rintro _ ⟨q,hq,rfl⟩
    exact c.mem_W (hkc hq)
  obtain ⟨U,D,hU,_,hm,hD,h⟩ := generalized_tube_lemma isCompact_singleton hL c.isOpen hsub
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hU T (hm (mem_singleton _))
  refine ⟨p,c,hp,hc,hkc,hcw,δ,hδ,?_⟩
  rw [c.target,P.interval]
  rintro ⟨r,x⟩ ⟨⟨hr,hr'⟩,hx⟩
  exact ⟨h ⟨hδU (by rw [Real.ball_eq_Ioo]; exact hr'),hD hx⟩,hr,trivial⟩

end Physical

end Curvature.Registration
