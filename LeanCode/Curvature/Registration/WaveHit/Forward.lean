import Curvature.Registration.WaveHit.Reach

/-!
# Returning the wave chart to the original time orientation

For `st:fd217-1:wave-hit`, the increasing terminal height becomes
strictly decreasing after reflection. The future maps to the model
past and the original normal has initial image minus the time axis.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)
open Temporal (Leaf inclusion)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)
local notation "B" => 𝓘(ℝ,Temporal.Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}
    {χ : OpenPartialHomeomorph N X}

namespace SlabChart
variable (U : SlabChart h G a χ)

private theorem reflect_mem {v : ℝ} (hv : v ∈ Icc 0 b) : b-v ∈ Icc 0 b :=
  ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩

theorem reflected_height {z : X} (hz : z ∈ ball (0:X) 3) :
    ContinuousOn (fun v => U.height (b-v,z)) (Icc 0 b) ∧
    StrictAntiOn (fun v => U.height (b-v,z)) (Icc 0 b) ∧ U.height (b-0,z) = 0 ∧
    ∀ v ∈ Icc 0 b, -2*v ≤ U.height (b-v,z) := by
  obtain ⟨hc,hm,he,hl⟩ := U.height_bound hz
  refine ⟨hc.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hv => reflect_mem hv),fun u hu v hv huv =>
      hm (reflect_mem hv) (reflect_mem hu) (sub_lt_sub_left huv _),by rwa [sub_zero],
    fun v hv => ?_⟩
  simpa only [sub_sub_cancel] using hl _ (reflect_mem hv)

theorem reflected_future {p : M} (hp : p ∈ U.W) (v : TangentSpace I p) :
    Timelike g v ∧ 0 < mvfderiv I (h.reflection.clock t) p v ↔
      G (U.Y p) (mvfderiv I U.Y p v) (mvfderiv I U.Y p v) < 0 ∧
      0 < G (U.Y p) (axis 0) (mvfderiv I U.Y p v) := by
  have hh := U.future hp (-v)
  rw [h.reverse_differential,neg_apply]
  simpa only [Timelike,map_neg,neg_apply,neg_neg,neg_lt_zero] using hh

theorem reflected_velocity (x : N) (v : ℝ) (hv : v ∈ Icc 0 b)
    (hp : h.reflection.labels F (v,x) ∈ U.W) :
    let q := fun r => h.reflection.labels F (r,x)
    ∃ V : Target, ‖V - axis 0‖ ≤ 1/100 ∧ HasDerivWithinAt (fun r => U.Y (q r))
      ((-Curvature.lapse I g (h.reflection.clock t) (q v)) • V) (Icc 0 b) v := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  intro q
  refine ⟨_,U.normal_bound hp,?_⟩
  have H := h.reverse.param.orbit x
  have hd := (H.path.mdifferentiableOn one_ne_zero v (h.interval.ge hv)).hasMFDerivWithinAt
  have hc : HasFDerivWithinAt (fun r => U.Y (q r))
      ((mvfderiv I U.Y (q v)).comp
        (mfderivWithin 𝓘(ℝ,ℝ) I q J.carrier v) : ℝ →L[ℝ] Target) J.carrier v :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
      ((U.smooth.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt v hd)
  have he : mfderivWithin 𝓘(ℝ,ℝ) I q J.carrier v 1 =
      normalVelocity I g (h.reflection.clock t) (q v) := H.velocity v (h.interval.ge hv)
  have hh : HasDerivWithinAt (fun r => U.Y (q r))
      (mvfderiv I U.Y (q v) (normalVelocity I g (h.reflection.clock t) (q v)) : Target)
      (Icc 0 b) v := by
    rw [← he]
    exact hc.hasDerivWithinAt.mono h.interval.ge
  rw [normalVelocity,h.reverse_normal,map_smul,map_neg,
    smul_neg,← neg_smul] at hh
  exact hh

def forward (hb : b ≤ 1) :
    Patch I g (h.reflection.clock t) (fun x => F (b,x)) (h.reflection.labels F) G χ b := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  let flip := fun z : Temporal.Model => (b-z.1,z.2)
  have hflip : MapsTo flip (strip b) (strip b) := fun z hz => ⟨reflect_mem hz.1,hz.2⟩
  have hD (v) (hv : v ∈ Icc 0 b) (z : X) (hz : z ∈ ball (0:X) 3) :
      flip (v,z) ∈ strip b := hflip ⟨hv,hz⟩
  refine ⟨U.Y,U.W,U.D ∘ flip,(fun v z => U.height (b-v,z)),h.lt,U.isOpen,
    h.reverse.space.slab.clock.continuous,U.smooth,U.ext,U.inj,U.inv,U.metric,
    fun _ hp => U.reflected_future hp,U.face,?_,U.D_continuous.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn hflip,
    fun v hv z hz => (U.D_spec (hD v hv z hz)).1,?_,
    fun v hv z hz => U.D_value (hD v hv z hz),?_,fun _ hz => U.reflected_height hz,
    fun _ hv => U.D_slice (reflect_mem hv),?_,?_,
    fun _ hv y => h.reverse.param.level _ (h.interval.ge hv) y,?_,?_,
    h.reverse.space.slab.lapse_pos,U.reflected_velocity,?_⟩
  · intro x hx
    have ht := h.param.level b (h.interval.ge (right_mem_Icc.mpr h.lt.le)) x
    refine ⟨by rw [h.reverse_clock,ht,zero_add,sub_self],U.terminal _ hx,?_⟩
    rw [pushedNormal,h.reverse_normal,map_neg]
    exact congrArg Neg.neg (U.top_normal hx ht)
  · intro v hv z hz
    have hh : t (U.D (flip (v,z))) = b-v := U.sectionOn.time _ (hD v hv z hz)
    rw [Function.comp_apply,h.reverse_clock,zero_add,hh,sub_sub_cancel]
  · intro p hp
    obtain ⟨ht,hz⟩ := U.coords_mem hp
    change t p ∈ Icc 0 b at ht
    rw [h.reverse_clock,zero_add]
    refine ⟨reflect_mem ht,hz,?_⟩
    change U.D (b-(b-t p),spatial U.Y p) = p
    rw [sub_sub_cancel]
    exact U.D_inv hp
  · intro x hx hx' v hv
    rw [h.reverse_labels,zero_add]
    exact U.center x hx hx' _ (reflect_mem hv)
  · intro s hs z hz
    obtain ⟨y,hy,hr⟩ := U.reach hb (reflect_mem hs) hz
    refine ⟨y,by rw [h.reverse_labels,zero_add]; exact hy,fun v hv => ?_⟩
    rw [h.reverse_labels,zero_add]
    exact hr _ ⟨sub_le_sub_left hv.2 _,sub_le_self _ hv.1⟩
  · intro x
    rw [h.reverse_labels,zero_add,sub_zero]
  · intro x
    exact h.reverse.space.slab.lapse_continuous.comp_continuousOn
      ((h.reverse.param.orbit x).path.continuousOn.mono h.interval.ge)
  · intro x
    exact U.smooth.continuous.comp_continuousOn
      ((h.reverse.param.orbit x).path.continuousOn.mono h.interval.ge)

end SlabChart

theorem patch_of_graphs (hG : Model G a) (hs : h.Smooth) (hl : ∀ p, lapse I g t p ≤ 1)
    (hb : b ≤ 1) (hg : graphs h G a χ) :
    Nonempty (Patch I g t (fun x => F (0,x)) F G χ b) := by
  letI := h.reflection.charts (t := t)
  letI := h.reflection.manifold (t := t)
  obtain ⟨c,e,hc,hg,he,hχ⟩ := hg
  have hl' (p : M) : lapse I g (h.reflection.clock t) p ≤ 1 := by rw [h.reverse_lapse]; exact hl _
  obtain ⟨U⟩ := SlabChart.of_graphs hG (h.reverse_smooth hs) hl' hc hg he hχ
  have h₁ : h.reverse.reflection.clock (h.reflection.clock t) = t := by
    funext p
    rw [h.reverse.reverse_clock,h.reverse_clock,sub_sub_cancel]
  have h₂ : h.reverse.reflection.labels (h.reflection.labels F) = F := by
    funext ⟨v,x⟩
    rw [h.reverse.reverse_labels,h.reverse_labels,sub_sub_cancel]
  have h₃ : (fun x => h.reflection.labels F (b,x)) = fun x => F (0,x) := by
    funext x
    rw [h.reverse_labels,zero_add,sub_self]
  have hh := U.forward hb
  rw [h₁,h₂,h₃] at hh
  exact ⟨hh⟩

end Curvature.Registration.WaveHit
