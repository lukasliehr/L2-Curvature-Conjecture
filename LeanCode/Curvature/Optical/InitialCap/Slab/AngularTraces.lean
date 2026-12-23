import Curvature.Optical.InitialCap.Affine
import Curvature.Optical.InitialCap.Slab.Lengths

/-!
# Angular defects and the tangential lapse derivative on the physical cap

Theorem `st:a19-angular-cap:traces`. For positive size this is the defect lemma, at size zero all
defects of the affine slice vanish. The reflected seed has the same levels with the opposite
directions and values, and the same lengths of the defects.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed flat)
open Angular (Sphere planeAt)
open Parabolic.Graph (Ambient)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-- The conclusions of Theorem `st:a19-angular-cap:traces` for one slice of size `η`. The lengths
are the Hilbert lengths of `C₀ = Π₀∇^σd_ωN₀`, of `H₀ = A₀^*g₀A₀-σ` and of `d_P d_ω b₀`. -/
structure AngularTraces (C : Slice) (Cc : ℝ) (Cr : ℝ → ℝ) (η : ℝ) : Prop where
  regular : ∀ x w, Dx C.u w x ≠ 0
  lapse_smooth : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ (fun z : Ambient × Sphere => C.b z.2 z.1)
  normal_smooth : ContMDiff 𝒜 𝓘(ℝ,Ambient) ∞ (fun z : Ambient × Sphere => C.N z.2 z.1)
  level : ∀ w v, Nonempty (Section C.u w v)
  ball : ∀ w v (S : Section C.u w v) (y : Ambient) (ρ : ℝ), 0 < ρ →
    S.two (C.angularLength w) (ball y ρ) + S.two (C.gramLength w) (ball y ρ) ≤
      ENNReal.ofReal (Cr ρ * η)
  whole : ∀ w v (S : Section C.u w v),
    S.two (C.lapseLength w) univ ≤ ENNReal.ofReal (Cc * η)

theorem AngularTraces.reflect {C : Slice} {Cc η : ℝ} {Cr : ℝ → ℝ} (h : AngularTraces C Cc Cr η) :
    AngularTraces C.reflect Cc Cr η := by
  have r := C.regular h.regular
  have hr (x : Ambient) (w : Sphere) : Dx C.reflect.u w x ≠ 0 := by
    rw [C.reflect_differential]
    exact neg_ne_zero.mpr (h.regular x (-w))
  have hs := bridge_smooth C.reflect (C.reflect.regular hr)
  have hu (w : Sphere) (x : Ambient) : C.u (x,-w) = -C.reflect.u (x,w) := (neg_neg _).symm
  have ht {w : Sphere} {v : ℝ} (S : Section C.reflect.u w v) (F : Ambient → ℝ) (K : Set Ambient) :
      S.two F K = (S.flip (u' := C.u) (hu w) rfl rfl).two F K := by
    rw [Section.two,Section.two]
    exact congrArg (fun μ : Measure Ambient => eLpNorm F 2 (μ.restrict K))
      (S.flip_area (hu w) rfl rfl C.g).symm
  refine ⟨hr,hs.1,hs.2,fun w v => ?_,fun w v S y ρ hρ => ?_,fun w v S => ?_⟩
  · obtain ⟨S⟩ := h.level (-w) (-v)
    exact ⟨S.flip (u' := C.reflect.u) (fun _ => rfl) (neg_neg w).symm (neg_neg v).symm⟩
  · rw [ht,ht,funext fun x => (C.reflect_lengths w x r).1,
      funext fun x => (C.reflect_lengths w x r).2.1]
    exact h.ball _ _ _ y ρ hρ
  · rw [ht,funext fun x => (C.reflect_lengths w x r).2.2]
    exact h.whole _ _ _

/-- At size zero the levels are planes and all defects vanish. -/
theorem Slice.Affine.traces {C : Slice} (h : C.Affine) (B : StripSelection.Frame) (Cc : ℝ)
    (Cr : ℝ → ℝ) : AngularTraces C Cc Cr 0 := by
  have hr (x : Ambient) (w : Sphere) : Dx C.u w x ≠ 0 := (h.covector w x).2
  have hs := bridge_smooth C (C.regular hr)
  have h₀ (w : Sphere) (x : Ambient) : (C.phys w).length x 0 = 0 := by
    change √(RicciCoordinates.form (C.g x) 0 0) = 0
    rw [map_zero,Real.sqrt_zero]
  have h₁ (w : Sphere) : C.angularLength w = fun _ => 0 := funext fun x => by
    refine (congrArg Real.sqrt (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_)).trans Real.sqrt_zero
    change (C.phys w).length x (C.proj w x (AngularChain.H (fun z => C.N z x) w _ _)) ^ 2 = 0
    rw [(h.defects w x _ _).1,h₀,sq,zero_mul]
  have h₂ (w : Sphere) : C.gramLength w = fun _ => 0 := funext fun x => by
    refine (congrArg Real.sqrt (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_)).trans Real.sqrt_zero
    exact (congrArg (· ^ 2) (h.defects w x (frame w i) (frame w j)).2.2.1).trans (by norm_num)
  have h₃ (w : Sphere) : C.lapseLength w = fun _ => 0 := funext fun x => by
    refine (congrArg Real.sqrt (Finset.sum_eq_zero fun i _ => ?_)).trans Real.sqrt_zero
    have hd := (h.lapse_derivatives w x (Or.inl rfl) (frame w i) (frame w i)).2.2
    change (C.phys w).length x (C.proj w x ((RicciCoordinates.field C.g x).inverse
      (fderiv ℝ (fun y => delta C.b w y (frame w i)) x))) ^ 2 = 0
    rw [hd,map_zero,map_zero,h₀,sq,zero_mul]
  have ht {w : Sphere} {v : ℝ} (S : Section C.u w v) (K : Set Ambient) :
      S.two (fun _ => 0) K = 0 := eLpNorm_zero'
  refine ⟨hr,hs.1,hs.2,fun w v => ?_,fun w v S y ρ _ => ?_,fun w v S => ?_⟩
  · rw [h.u]
    exact ⟨affineSection w v (B.orthogonal w) (B.last w)⟩
  · rw [h₁,h₂,ht,add_zero]
    exact zero_le
  · rw [h₃,ht]
    exact zero_le

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Theorem `st:a19-angular-cap:traces`, for the seed `U` and for the seed `-U(x,-ω)`. The fields do
not use the lapse `n` of the slice. -/
theorem angular_traces (P : Choices p) :
    ∃ (ηs Cc : ℝ) (Cr : ℝ → ℝ), ηs ∈ Ioc (0:ℝ) (min p.η₁ P.threshold) ∧ 0 < Cc ∧
      (∀ ρ, 0 < ρ → 0 < Cr ρ) ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame)
        {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x), D.d.η.toReal ≤ ηs →
          AngularTraces (slice P D hs B hn hp) Cc Cr D.d.η.toReal ∧
          AngularTraces (slice P D hs B hn hp).reflect Cc Cr D.d.η.toReal := by
  obtain ⟨ηg,Cc,Cr,hη,hC,hr,h⟩ := cap_defects P
  refine ⟨ηg,Cc,Cr,hη,hC,hr,fun D hs B n hn hp hd => ?_⟩
  have ht : AngularTraces (slice P D hs B hn hp) Cc Cr D.d.η.toReal := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ D.d.η.toReal).eq_or_lt with hz | hz
    · rw [← hz]
      exact (slice_affine P D hs B hz.symm hn hp).traces B Cc Cr
    · have h' := h D hs B hn hp hz hd
      exact ⟨h'.regular,h'.lapse_smooth,h'.normal_smooth,h'.level,h'.ball,h'.whole⟩
  exact ⟨ht,ht.reflect⟩

end Curvature.Optical.InitialCap
