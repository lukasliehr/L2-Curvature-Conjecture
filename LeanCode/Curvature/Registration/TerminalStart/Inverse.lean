import Curvature.Registration.TerminalStart.Setting

/-!
# One inverse over the entire closed coordinate cap

In st:fd034-2:terminal-start the open set is shrunk by strict height
and boost inequalities before applying the compact inverse theorem.
The width is uniform on the closed ball, with no loss at its edge.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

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
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace TerminalSetting
attribute [local instance] Change.charts Change.manifold

variable {d} (A : TerminalSetting d)

abbrev translatedBoost := tilt I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν

def shortRegion := (A.W ∩ A.translatedBoost ⁻¹' Iio (5/4)) ∩
  (fun q => A.Y q 0) ⁻¹' Ioi (-(1/2))

theorem short_registration (hr : R1 I g (d.physical.shift.clock t) A.Y
    A.ref.G A.ref.ν A.setup.U₁ A.W) :
    R1 I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν A.setup.U₁ A.shortRegion := by
  have hc : ContinuousOn A.translatedBoost A.W :=
    d.physical.translate.tilt_continuous A.ref.G_smooth.continuousOn A.setup.subV
      (A.ref.ν_smooth.continuousOn.mono A.setup.subV)
      (fun q _ => Identification.smoothAt_of_extensions A.registered.solution.extensions q)
      (fun _ hx => (hr.atPoint _ hx).mem)
  have hy : Continuous (fun q => A.Y q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp A.registered.solution.smooth.continuous
  exact ⟨(hc.isOpen_inter_preimage hr.openSet isOpen_Iio).inter (isOpen_Ioi.preimage hy),
    fun _ hx => hr.atPoint _ hx.1.1⟩

theorem short_bounds {q : M} (hq : q ∈ A.shortRegion) :
    tilt I g t A.Y A.ref.G A.ref.ν q ≤ 5/4 ∧ A.Y q 0 ∈ Icc (-(1/2)) 0 := by
  have ht : A.translatedBoost q < 5/4 := hq.1.2
  have hn : normal I g (d.physical.shift.clock t) q = normal I g t q :=
    (d.physical.translate_clock _).2.2.2
  unfold translatedBoost tilt pushedNormal at ht
  rw [hn] at ht
  refine ⟨ht.le,(show -(1/2) < A.Y q 0 from hq.2).le,?_⟩
  rw [show A.Y q = d.reference.y.toFun (A.Φ q) from A.coordinates _ hq.1.1,
    d.reference.time _ (A.image hq.1.1)]
  exact d.reference.terminal_nonpositive A.terminal _

theorem cap_values {x : X} (hx : x ∈ closedBall (0:X) p.R) :
    (d.capInverse x).val ∈ A.shortRegion ∧
    A.registered.coord (d.capInverse x).val = (p.upper-p.lower,x) ∧
    A.Y (d.capInverse x).val = Einstein.point 0 x := by
  have hr := p.R_lt.trans (p.R₂_lt.trans p.R₃_lt)
  have hx' := mem_closedBall_zero_iff.mp hx
  have hk := d.capInverse_mem hr.le hx'
  let q := d.translated (d.capInverse x)
  have hb : q ∈ A.setup.base := by
    rw [A.base]
    exact d.K_mono (p.R_lt.trans p.R₂_lt).le hk
  have ht : A.setup.target q = Einstein.point 0 x :=
    (A.capMap q (A.setup.subset hb)).trans (d.capInverse_spec (hx'.trans hr.le)).2.2
  obtain ⟨hv,hn⟩ := A.setup.traces hb
  obtain ⟨hy,hp,_⟩ := A.registered.trace q
  have he : A.Y q.val = Einstein.point 0 x := hy.trans (hv.trans ht)
  have hν : A.translatedBoost q.val = 1 := by
    have hu : A.Y q.val ∈ A.ref.V := by
      rw [show A.Y q.val = A.setup.target q from hy.trans hv]
      exact A.setup.target_mem (A.setup.subset hb)
    have H : pushedNormal I g (d.physical.shift.clock t) A.Y q.val = A.ref.ν (A.Y q.val) :=
      hp.trans (hn.trans (congrArg A.ref.ν (hy.trans hv).symm))
    rw [translatedBoost,tilt,H,A.ref.ν_unit _ hu,neg_neg]
  refine ⟨⟨⟨A.neighborhood _ hk,show A.translatedBoost q.val < 5/4 from by rw [hν]; norm_num⟩,
    show -(1/2) < A.Y q.val 0 from by rw [he,Einstein.point_time]; norm_num⟩,?_,he⟩
  have htime : d.physical.shift.clock t q.val = p.upper-p.lower :=
    q.property.trans (d.cap_top A.terminal)
  change (d.physical.shift.clock t q.val,Einstein.spacePart (A.Y q.val)) = _
  rw [htime,he,Einstein.spacePart_point]

theorem short_inverse (hr : R1 I g (d.physical.shift.clock t) A.Y
    A.ref.G A.ref.ν A.setup.U₁ A.W) :
    ∃ (q : M) (C : Temporal.ClockChart I d.physical.forward.toDomain
        (d.physical.shift.clock t) q),
      ⇑C.e = A.registered.coord ∧ C.e.source ⊆ A.shortRegion ∧
      (∀ x ∈ closedBall (0:X) p.R, C.e.symm (p.upper-p.lower,x) = (d.capInverse x).val) ∧
      ∃ δ : ℝ, 0 < δ ∧ (Icc 0 (p.upper-p.lower) ∩
        Ioo (p.upper-p.lower-δ) (p.upper-p.lower+δ)) ×ˢ closedBall (0:X) p.R ⊆ C.e.target := by
  let D := closedBall (0:X) p.R
  let j := fun x => (d.capInverse x).val
  let K := j '' D
  have hj : ContinuousOn j D := continuous_subtype_val.comp_continuousOn
    (d.capInverse_continuous.mono (closedBall_subset_closedBall
      (p.R_lt.trans (p.R₂_lt.trans p.R₃_lt)).le))
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hj
  have hn : K.Nonempty := (nonempty_closedBall.mpr p.R_pos.le).image _
  have hs : K ⊆ A.shortRegion := by
    rintro _ ⟨x,hx,rfl⟩
    exact (A.cap_values hx).1
  have hi : InjOn A.registered.coord K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have h := (A.cap_values hx).2.1.symm.trans (he.trans (A.cap_values hy).2.1)
    exact congrArg j (congrArg Prod.snd h)
  have he : A.registered.coord '' K = {p.upper-p.lower} ×ˢ D := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [show A.registered.coord (j x) = _ from (A.cap_values hx).2.1]
      exact ⟨rfl,hx⟩
    · obtain ⟨s,x⟩ := z
      rintro ⟨h,hx⟩
      change s = p.upper-p.lower at h
      subst s
      exact ⟨_,⟨x,hx,rfl⟩,(A.cap_values hx).2.1⟩
  obtain ⟨q,C,_,hC,hK,hW,hd⟩ := d.physical.translate.cap_start_inverse A.setup.smooth
    A.registered.solution.smooth A.registered.solution.extensions A.setup.axis
    (A.short_registration hr) hk hn hs hi he
  refine ⟨q,C,hC,hW,?_,hd⟩
  intro x hx
  have hh : C.e (j x) = (p.upper-p.lower,x) :=
    (congrFun hC _).trans (A.cap_values hx).2.1
  exact (congrArg C.e.symm hh.symm).trans (C.e.left_inv (hK ⟨x,hx,rfl⟩))

end TerminalSetting
end Curvature.Registration
