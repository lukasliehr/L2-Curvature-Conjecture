import Curvature.Registration.TerminalMargin.Basic

/-!
# Transport of the terminal comparison cuts

For `st:registration:comparison-margin:terminal`, use the original
normal product on the original leaf subtypes. Both directions use
the same bound C₁, also when the times coincide.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.TerminalMargin
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    {d : MatchedData p I g J t F γ I' g' J' τ}

local notation "T" => 𝓘(ℝ,Model)

variable (L : TerminalMargin d) {x : X} {z : Model}

/-- The strict cut in the original full fibre. -/
def cut (s : J) : Set (Leaf J t s) :=
  {q | ∃ x : X, ‖x‖ < p.r₀ s.val ∧ q.val = L.P (s.val,x)}

def inner (_L : TerminalMargin d) (r : ℝ) : Set (Leaf J t d.c) :=
  {q | q ∈ d.ψ.source ∧ (d.ψ q).val ∈ d.reference.y.source ∧ ‖d.capSpace q‖ < r}

def label (q : M) := Einstein.spacePart (d.reference.y.toFun (L.Φ q))

theorem label_eq {s : ℝ} (hs : s ∈ Icc p.b₀ 0) (hx : ‖x‖ < p.r₀ s) :
    L.label (L.P (s,x)) = x := by
  have hm := L.subset (L.contains (show (s,x) ∈ L.D from ⟨hs,hx.le⟩))
  exact congrArg Einstein.spacePart (L.value hm) |>.trans (Einstein.spacePart_point _ _)

theorem cut_image (s : J) :
    inclusion J t s '' L.cut s = L.P '' ({s.val} ×ˢ ball (0:X) (p.r₀ s.val)) := by
  ext q
  constructor
  · rintro ⟨q,⟨x,hx,he⟩,rfl⟩
    exact ⟨(s.val,x),⟨rfl,mem_ball_zero_iff.mpr hx⟩,he.symm⟩
  · rintro ⟨⟨a,x⟩,⟨ha,hx⟩,rfl⟩
    change a = s.val at ha
    subst a
    have hm := L.subset (L.contains (show (s.val,x) ∈ L.D from
      ⟨L.interval.le s.property,(mem_ball_zero_iff.mp hx).le⟩))
    exact ⟨⟨_,L.time hm⟩,⟨x,mem_ball_zero_iff.mp hx,rfl⟩,rfl⟩

theorem section_ball : BallSection t (spatial L.Y) L.P p.b₀ 0 p.r₀ := by
  have hm : ballDomain p.b₀ 0 p.r₀ ⊆ p.Eplus p.b₀ := fun _ hz =>
    L.subset (L.contains ⟨hz.1,hz.2.le⟩)
  refine ⟨L.sectionOn.continuous.mono hm,fun s hs x hx =>
    L.sectionOn.left (s,x) (hm ⟨hs,hx⟩),?_⟩
  intro s hs x hx
  refine ⟨L.P '' p.Eplus p.b₀,
    L.open_image.mem_nhds (mem_image_of_mem L.P (hm ⟨hs,hx⟩)),?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  exact congrArg L.P ((L.sectionOn.left _ hu).symm.trans (he.trans (L.sectionOn.left _ hv)))

theorem transport (u v : J) (hx : ‖x‖ < p.r₀ u.val)
    (q : Leaf J t u) (hq : q.val = L.P (u.val,x))
    (hm : ∀ w ∈ uIcc u.val v.val, ‖x‖ + p.C₁*|w-u.val| < p.r₀ w) :
    let q' := d.physical.leafFlow u v q
    ∃ y : X, ‖y‖ < p.r₀ v.val ∧ q'.val = L.P (v.val,y) ∧ ‖y-x‖ ≤ p.C₁*|v.val-u.val| := by
  let B := L.section_ball
  have hu := L.interval.le u.property
  have hv := L.interval.le v.property
  let z : ball (0:X) (p.r₀ u.val) := ⟨x,mem_ball_zero_iff.mpr hx⟩
  have hp : q = B.atTime u hu z := Subtype.ext hq
  have hl (s) (hs : s ∈ Icc p.b₀ 0) (y : X) (hy : ‖y‖ < p.r₀ s) :=
    L.speed (s,y) (L.subset (L.contains ⟨hs,hy.le⟩))
  have he := d.physical.ball_flow B (by unfold CapParameters.r₀; fun_prop)
    ((spatial_smooth L.regular).mdifferentiable (by simp)) hl hu hv z hm v right_mem_uIcc
  rw [hp]
  exact ⟨_,(B.mem_cut _ _ _).mp he.1 |>.1,((B.mem_cut _ _ _).mp he.1).2.symm,he.2⟩

theorem forward_point (u v : J) (huv : u ≤ v) (hx : ‖x‖ < p.r₀ u.val)
    (q : Leaf J t u) (hq : q.val = L.P (u.val,x)) :
    let q' := d.physical.leafFlow u v q
    ∃ y : X, ‖y‖ < p.r₀ v.val ∧ q'.val = L.P (v.val,y) ∧ ‖y-x‖ ≤ p.C₁*|v.val-u.val| :=
  L.transport u v hx q hq (fun _ hw => p.forward_margin huv hx hw)

theorem forward (u v : J) (huv : u ≤ v) :
    MapsTo (d.physical.leafFlow u v) (L.cut u) (L.cut v) ∧
    ∀ q ∈ L.cut u, ‖L.label (d.physical.leafFlow u v q).val - L.label q.val‖ ≤
      p.C₁*|v.val-u.val| := by
  have he (q : Leaf J t u) (hq : q ∈ L.cut u) :
      d.physical.leafFlow u v q ∈ L.cut v ∧
      ‖L.label (d.physical.leafFlow u v q).val - L.label q.val‖ ≤ p.C₁*|v.val-u.val| := by
    obtain ⟨x,hx,hq'⟩ := hq
    obtain ⟨y,hy,hy',hb⟩ := L.forward_point u v huv hx q hq'
    refine ⟨⟨y,hy,hy'⟩,?_⟩
    rw [hy',hq',L.label_eq (L.interval.le v.property) hy,L.label_eq (L.interval.le u.property) hx]
    exact hb
  exact ⟨fun _ hq => (he _ hq).1,fun _ hq => (he _ hq).2⟩

theorem backward_point (v : J) {r : ℝ} (hr : r+(p.C₁+p.Cb)*|p.b₀| < p.R₀)
    (hx : ‖x‖ < r) :
    let q' := d.physical.leafFlow d.c v (d.capInverse x)
    ∃ y : X, ‖y‖ < p.r₀ v.val ∧ q'.val = L.P (v.val,y) ∧ ‖y-x‖ ≤ p.C₁*|v.val| := by
  have hm (w) (hw : w ∈ uIcc d.c.val v.val) :
      ‖x‖ + p.C₁*|w-d.c.val| < p.r₀ w := by
    rw [d.zero,sub_zero]
    exact p.backward_margin hr hx (uIcc_subset_Icc (L.interval.le d.c.property)
      (L.interval.le v.property) hw)
  have hc : ‖x‖ < p.r₀ d.c.val := by simpa using hm _ left_mem_uIcc
  have hx' : ‖x‖ < p.R := by
    rw [d.zero,CapParameters.r₀,mul_zero,add_zero] at hc
    unfold CapParameters.R
    linarith [p.theta_pos]
  have hq : (d.capInverse x).val = L.P (d.c.val,x) :=
    (L.cap_inverse x hx').symm.trans (congrArg (fun s => L.P (s,x)) d.zero.symm)
  simpa only [d.zero,sub_zero] using L.transport d.c v hc _ hq hm

theorem backward (v : J) {r : ℝ} (hr : r+(p.C₁+p.Cb)*|p.b₀| < p.R₀) :
    MapsTo (d.physical.leafFlow d.c v) (L.inner r) (L.cut v) ∧
    ∀ q ∈ L.inner r, ‖L.label (d.physical.leafFlow d.c v q).val - L.label q.val‖ ≤ p.C₁*|v.val| := by
  have hr' : r ≤ p.R₀ := by
    have h := mul_nonneg (add_nonneg p.rate_pos.le p.Cb_pos.le) (abs_nonneg p.b₀)
    linarith
  have he (q : Leaf J t d.c) (hq : q ∈ L.inner r) :
      d.physical.leafFlow d.c v q ∈ L.cut v ∧
      ‖L.label (d.physical.leafFlow d.c v q).val - L.label q.val‖ ≤ p.C₁*|v.val| := by
    let x := d.capSpace q
    have hx : ‖x‖ < r := hq.2.2
    have hq' : d.capInverse x = q := d.capInverse_left (r := r)
      (hr'.trans (le_add_of_nonneg_right p.theta_pos.le)) ⟨hq.1,hq.2.1,hx.le⟩
    obtain ⟨y,hy,hy',hb⟩ := L.backward_point v hr hx
    rw [hq'] at hy'
    have h₀ : ‖x‖ < p.r₀ 0 := by simpa [CapParameters.r₀] using hx.trans_le hr'
    have hq'' : q.val = L.P (0,x) := by
      rw [L.cap_inverse x (by unfold CapParameters.R; linarith [p.theta_pos]),hq']
    refine ⟨⟨y,hy,hy'⟩,?_⟩
    rw [hy',hq'',L.label_eq (L.interval.le v.property) hy,
      L.label_eq (right_mem_Icc.mpr p.b₀_neg.le) h₀]
    exact hb
  exact ⟨fun _ hq => (he _ hq).1,fun _ hq => (he _ hq).2⟩

end Curvature.Registration.TerminalMargin
