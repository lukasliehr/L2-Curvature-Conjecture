import Curvature.Initial.ForcedStrip.FirstNormal.Half.Q
import Curvature.Initial.ForcedStrip.VectorTrace.Path

/-!
# Addition and real scaling of the normal forcing

Lemma 49.16 (`st:initial-angular:r-forcing`). Take the horizontal norm
on the pullback of a real scalar and then its second norm in time.
A finite mixed norm allows an exceptional set of times.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)
open Continuity (times)
open Norms (leafH mixedH timeLp timeMeasure size Horizontal Represents)
open VectorTrace.Time (size_sum size_sub)

variable {F : Phase} {w : Sphere} {f g h : Ambient → ℝ} {a b : ℝ≥0∞}
    {ρ : ℝ}

theorem scalar_measurable (hf : ContinuousOn f (F.S w)) (ρ : ℝ) :
    AEMeasurable (fun s => leafH F w s ρ f) timeMeasure :=
  aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    (Measurable.scalar hf ρ).measurable

theorem leaf_add (F : Phase) (w : Sphere) (s ρ : ℝ) (f g : Ambient → ℝ) :
    leafH F w s ρ (fun x => f x + g x) ≤ leafH F w s ρ f + leafH F w s ρ g := by
  let z := fun y => (F.pullScalar w f s y : ℂ)
  let t := fun y => (F.pullScalar w g s y : ℂ)
  have he : (fun y => (F.pullScalar w (fun x => f x + g x) s y : ℂ)) =
      (fun y => ∑ i : Fin 2, ![z,t] i y) := by
    funext y
    simp [Fin.sum_univ_two,z,t,Phase.pullScalar]
  rw [leafH,he]
  refine (size_sum ![z,t]).trans_eq ?_
  rw [Fin.sum_univ_two]
  rfl

theorem leaf_sub (F : Phase) (w : Sphere) (s ρ : ℝ) (f g : Ambient → ℝ) :
    leafH F w s ρ (fun x => f x - g x) ≤ leafH F w s ρ f + leafH F w s ρ g := by
  have he : (fun y => (F.pullScalar w (fun x => f x - g x) s y : ℂ)) =
      fun y => (F.pullScalar w f s y : ℂ) - (F.pullScalar w g s y : ℂ) :=
    funext fun _ => Complex.ofReal_sub ..
  rw [leafH,he]
  exact size_sub _ _

theorem leaf_scale (F : Phase) (w : Sphere) (s ρ c : ℝ) (f : Ambient → ℝ) :
    leafH F w s ρ (fun x => c * f x) ≤ ‖c‖ₑ * leafH F w s ρ f := by
  let u := fun y => (F.pullScalar w f s y : ℂ)
  have he : (fun y => (F.pullScalar w (fun x => c * f x) s y : ℂ)) =
      fun y => (c:ℂ) * u y := funext fun _ => Complex.ofReal_mul ..
  rw [leafH,he,leafH]
  by_cases hc : c = 0
  · have hz : Represents (fun _ : Plane => (0:ℂ)) (0 : Horizontal ρ) := by
      refine ⟨locallyIntegrable_zero,?_⟩
      apply Subtype.ext
      funext φ
      rw [map_zero,Sobolev.VectorDistribution.L1Loc.injection_ofFunction]
      simp
    simp only [hc,Complex.ofReal_zero,zero_mul,hz.size_eq,enorm_zero]
    exact zero_le
  by_cases ht : size ρ u = ⊤
  · change _ ≤ ‖c‖ₑ * size ρ u
    rw [ht,ENNReal.mul_top (enorm_ne_zero.mpr hc)]
    exact le_top
  obtain ⟨v,hv⟩ := Norms.finite_iff.mp ht
  have hh : Represents (fun y => (c:ℂ) * u y) ((c:ℂ) • v) := by
    simpa using Represents.sum (ι := Unit) (u := fun _ => v) (f := fun _ => u)
      (fun _ => hv) (fun _ => (c:ℂ))
  change _ ≤ ‖c‖ₑ * size ρ u
  rw [hh.size_eq,hv.size_eq,enorm_smul,← ofReal_norm,Complex.norm_real,ofReal_norm]

theorem mixed_combine (hf : ContinuousOn f (F.S w)) (hg : ContinuousOn g (F.S w))
    (hh : ContinuousOn h (F.S w)) (he : ∀ s ∈ times 2, leafH F w s ρ h ≤
      leafH F w s ρ f + leafH F w s ρ g) :
    mixedH F w 2 ρ h ≤ mixedH F w 2 ρ f + mixedH F w 2 ρ g := by
  simpa only [one_mul,mixedH] using FirstNormal.Half.time_sum (A := 1) (B := 1)
    (scalar_measurable hh ρ) (scalar_measurable hf ρ) (scalar_measurable hg ρ)
    ((show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc).mono
      fun s hs => by simpa only [one_mul] using he s hs)

structure Negative (F : Phase) (w : Sphere) (f : Ambient → ℝ) (a : ℝ≥0∞) : Prop where
  continuous : ContinuousOn f (F.S w)
  bound : mixedH F w 2 (-3/2) f ≤ a

namespace Negative

theorem enlarge (hf : Negative F w f a) (ha : a ≤ b) : Negative F w f b :=
  ⟨hf.continuous,hf.bound.trans ha⟩

theorem add (hf : Negative F w f a) (hg : Negative F w g b) :
    Negative F w (fun x => f x + g x) (a+b) :=
  ⟨hf.continuous.add hg.continuous,
    (mixed_combine hf.continuous hg.continuous (hf.continuous.add hg.continuous)
      (fun _ _ => leaf_add ..)).trans (add_le_add hf.bound hg.bound)⟩

theorem sub (hf : Negative F w f a) (hg : Negative F w g b) :
    Negative F w (fun x => f x - g x) (a+b) :=
  ⟨hf.continuous.sub hg.continuous,
    (mixed_combine hf.continuous hg.continuous (hf.continuous.sub hg.continuous)
      (fun _ _ => leaf_sub ..)).trans (add_le_add hf.bound hg.bound)⟩

theorem scale (hf : Negative F w f a) (c : ℝ) :
    Negative F w (fun x => c * f x) (‖c‖ₑ * a) := by
  have hc : ContinuousOn (fun x => c * f x) (F.S w) := continuousOn_const.mul hf.continuous
  exact ⟨hc,(Norms.time_le 2 _ (scalar_measurable hc (-3/2))
    (scalar_measurable hf.continuous (-3/2)) (fun _ _ => leaf_scale ..)).trans
      (mul_le_mul_right hf.bound _)⟩

theorem neg (hf : Negative F w f a) : Negative F w (fun x => -f x) a := by
  simpa only [neg_one_mul,enorm_neg,enorm_one,one_mul] using hf.scale (-1)

theorem congr (hf : Negative F w f a) (he : EqOn f h (F.S w)) : Negative F w h a := by
  have hc := hf.continuous.congr he.symm
  refine ⟨hc,le_trans ?_ hf.bound⟩
  rw [← one_mul (mixedH F w 2 (-3/2) f)]
  refine Norms.time_le _ _ (scalar_measurable hc _) (scalar_measurable hf.continuous _)
    fun s hs => ?_
  rw [one_mul]
  exact le_of_eq (congrArg (Norms.size (-3/2)) (funext fun y =>
    congrArg Complex.ofReal (he (F.mem w (z := (s,y)) ⟨hs,trivial⟩)).symm))

end Negative
end Curvature.Initial.ForcedStrip.Forcing
