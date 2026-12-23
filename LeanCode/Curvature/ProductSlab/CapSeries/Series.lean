import Curvature.ProductSlab.CapSeries.Labels

/-!
# First derivatives over an interval as signed cut integrals

For Lemma `st:fd161-2:cap-series`. Over I the four first derivatives of the path
`A(t)h_in + ∫_I χ_s(t)A(t)h_s ds` split into the signed operators of the cylinder lemma, cut to
`s ≤ t ≤ b`. The initial mask `a ≤ t ≤ b` is one on I. The splitting takes place before the birth
cuts, for each pair on the whole prefix.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (W product transform)
open Fourier.ProductL2 (slice)
open Impulse (Slab clamp cube cutPath mask masked masked_ae spread₀ spread₀_integrable
  spread₀_integral windowIn window_value)
open Restart.Completed (Graph)
open Wave (Point)
open Wave.Normal

section Cuts

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {t : Y → ℝ}

/-- The cut to `[a,b]` of a birth cut at `s ≥ a` is the cut to `[s,b]`. -/
theorem windowed_masked (ht : Measurable t) {a s : ℝ} (b : ℝ) (h : a ≤ s) (g : Lp ℂ 2 μ) :
    windowed t a b (masked ℂ t s g) = windowed t s b g := by
  refine Lp.ext ?_
  filter_upwards [windowed_ae ht a b (masked ℂ t s g),windowed_ae ht s b g,
    masked_ae (𝕜 := ℂ) ht s g] with y h₁ h₂ h₃
  rw [h₁,h₂,h₃,windowMask,windowMask,mask]
  by_cases hs : s ≤ t y
  · rw [if_pos hs,one_smul]
    simp only [h.trans hs,hs,true_and]
  · rw [if_neg hs,zero_smul,mul_zero,if_neg fun hc => hs hc.1,zero_mul]

/-- The cut to I of an integral of birth cuts over the pairs born in I. -/
theorem windowed_births {S : ℝ} {X : Type*} [NormedAddCommGroup X] (ht : Measurable t)
    (I : Window S) {T : X → Lp ℂ 2 μ} (h₀ : T 0 = 0) {k : ℝ → X}
    (hc : Integrable (fun s => masked ℂ t s (T (spread₀ I k s))) (stripTime 0 S)) :
    windowed t I.a I.b (∫ s, masked ℂ t s (T (spread₀ I k s)) ∂stripTime 0 S) =
      ∫ s, windowed t s I.b (T (k s)) ∂stripTime I.a I.b := by
  refine ((windowed t I.a I.b).integral_comp_comm hc).symm.trans ?_
  refine (spread₀_integral (W := I) (f := fun s x => windowed t I.a I.b (masked ℂ t s (T x)))
    (fun s => by rw [h₀,map_zero,map_zero]) k).trans ?_
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    windowed_masked ht I.b hs.1 _)

end Cuts

section Path

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Impulse.Data G η X)
    (H : G.product.Eikonal) (I : Window S) (L : ℝ) (j : Fin 4) {k₀ : X} {k : ℝ → X}

/-- The cut value `1_{s_γ ≤ t ≤ b} M_{Y,j,σ_γ} f_γ` of a label. -/
def cutValue (k₀ : X) (k : ℝ → X) (γ : (capLabels I).Γ) :
    Lp ℂ 2 (G.product.volumeOn (Impulse.cylinder S L)) :=
  windowed Prod.fst (capBirth I γ) I.b (H.capIntegral (capSign I γ) L j (capFamily I D k₀ k γ))

/-- The frame class of an uncut pair is the sum of its two signed operators. -/
theorem frameClass_paired (x : X) : frameClass G L (legField j) (D.path x) =
    ∑ ε, H.capIntegral ε L j (pairedInput D ε x) := frame_paired D H L j x

theorem cutValue_integral (hi : Integrable (cutValue D H I L j k₀ k) (capLabels I).ν) :
    ∫ γ, cutValue D H I L j k₀ k γ ∂(capLabels I).ν =
      windowed Prod.fst I.a I.b (frameClass G L (legField j) (D.path k₀)) +
        ∫ s, windowed Prod.fst s I.b (frameClass G L (legField j) (D.path (k s)))
          ∂stripTime I.a I.b := by
  let K (σ : Sign) (s : ℝ) : Lp ℂ 2 (G.product.volumeOn (Impulse.cylinder S L)) :=
    windowed Prod.fst s I.b (H.capIntegral σ L j (pairedInput D σ (k s)))
  have hK : ∀ σ s, cutValue D H I L j k₀ k ((capLabels I).tagged σ s) = K σ s.val := fun _ _ => rfl
  have hc := (cap_integrable I hK).mp hi
  refine (cap_integral I hK hc).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [frameClass_paired D H,map_sum]
    rfl
  · rw [← integral_finsetSum _ fun σ _ => hc σ]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change ∑ σ, K σ s = windowed Prod.fst s I.b _
    rw [frameClass_paired D H,map_sum]

/-- The cut to I of a frame class of the path of a pair family. -/
theorem frameClass_window (hk : Integrable k (stripTime I.a I.b)) (F : Impulse.FrameField) :
    windowed Prod.fst I.a I.b (frameClass G L F (pairedPath D k₀ (spread₀ I k))) =
      windowed Prod.fst I.a I.b (frameClass G L F (D.path k₀)) +
        ∫ s, windowed Prod.fst s I.b (frameClass G L F (D.path (k s))) ∂stripTime I.a I.b := by
  have hc := frameClass_cut D (spread₀_integrable (W := I) hk) L F
  have hp : D.path 0 = 0 := (D.orbits.orbit G.lt).map_zero
  have h₀ : frameClass G L F (D.path 0) = 0 :=
    (congrArg (frameClass G L F) hp).trans (frameClass G L F).map_zero
  have h₁ := windowed_births (T := fun x => frameClass G L F (D.path x)) measurable_fst I h₀ hc.1
  have h₂ : frameClass G L F (pairedPath D k₀ (spread₀ I k)) = frameClass G L F (D.path k₀) +
      frameClass G L F (cutPath D.A (spread₀ I k)) :=
    (frameClass G L F).map_add (D.path k₀) (cutPath D.A (spread₀ I k))
  rw [← hc.2] at h₁
  exact (congrArg (windowed Prod.fst I.a I.b) h₂).trans
    (((windowed Prod.fst I.a I.b).map_add _ _).trans (congrArg (_ + ·) h₁))

/-- Over I the first derivatives of the path of a pair family are the integrals of the cut signed
values over the labels. -/
theorem window_series (hk : Integrable k (stripTime I.a I.b))
    (hi : Integrable (cutValue D H I L j k₀ k) (capLabels I).ν) :
    windowed Prod.fst I.a I.b (frameClass G L (legField j) (pairedPath D k₀ (spread₀ I k))) =
      ∫ γ, cutValue D H I L j k₀ k γ ∂(capLabels I).ν :=
  (frameClass_window D I L hk (legField j)).trans (cutValue_integral D H I L j hi).symm

/-- The time slices over I of the frame classes of a path on the prefix. -/
theorem window_slices {Y : C(Icc 0 S, Graph η)} {y : C(Icc I.a I.b, Graph η)}
    (hy : Y.comp (windowIn I) = y) (F : Impulse.FrameField) : ∀ᵐ t ∂stripTime I.a I.b,
      (fun x => windowed Prod.fst I.a I.b (frameClass G L F Y) (t,x)) =ᵐ[volume.restrict (cube L)]
        F.value G t (y (projIcc I.a I.b I.lt.le t)) := by
  have h₀ : ∀ᵐ p ∂G.volumeOn (Impulse.cylinder S L), windowed Prod.fst I.a I.b
      (frameClass G L F Y) p = windowMask I.a I.b p.1 * G.frameMap L F Y p :=
    windowed_ae (μ := G.product.volumeOn (Impulse.cylinder S L)) measurable_fst I.a I.b
      (frameClass G L F Y)
  have hs := ae_mono (Measure.restrict_mono_set volume I.sub) (G.slices_of_ae L h₀)
  have hf := ae_mono (Measure.restrict_mono_set volume I.sub) (G.frameMap_slices L F Y)
  filter_upwards [hs,hf,ae_restrict_mem measurableSet_Icc] with t h₁ h₂ ht
  filter_upwards [h₁,h₂] with x k₁ k₂
  rw [k₁,k₂,windowMask,if_pos (show I.a ≤ t ∧ t ≤ I.b from ht),one_mul,← hy,
    window_value Y G.lt.le ht]
  rfl

end Path

end Curvature.ProductSlab.FixedPhase
