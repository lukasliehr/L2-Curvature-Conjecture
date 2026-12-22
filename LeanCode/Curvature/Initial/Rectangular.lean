import Curvature.Initial.Rectangular.Expansion
import Curvature.Initial.RectangularLimit

/-!
# Rectangular multipliers on a disk

Lemma 62.12 (`st:initial-dd:near-supply:series`). Sum over the
four orthants before taking the limit. The resulting constant is
independent of the measurable spectral coordinates, which need
not be injective. The restricted version uses only Borel data on
the given domains.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

variable {l L R A M : ℝ} {S : Set X} {K : X → X → ℂ}
    {b : X → Point → ℂ} {y : X → Point}

/-- It suffices to have measurable sections on the closed domain. -/
theorem estimate_slices (hL : 0 < L) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hS : MeasurableSet S) (hy : Measurable y) (hy' : MapsTo y S (box l L R))
    (hK : Measurable (Function.uncurry K)) (hi : ∀ x, IntegrableOn (K x) S)
    (hb : ∀ E : Set X, MeasurableSet E → E ⊆ S →
      eLpNorm (fun x => ∫ ξ in E, K x ξ) 2 volume ≤ ENNReal.ofReal M)
    (hm : ∀ u ∈ box l L R, Measurable (fun x => b x u))
    (hd : ∀ x, Nonempty (Bounds l L R A (b x))) :
    eLpNorm (fun x => ∫ ξ in S, K x ξ * b x (y ξ)) 2 volume ≤
      ENNReal.ofReal (4 * (1+L) * (1+R)^2 * A * M) := by
  refine RectangularLimit.estimate (v := fun x ξ => b x (y ξ))
    hS hK hi hM hb Cell (coeff l L R b)
    (fun n c => y ⁻¹' active l L R n c) (mass l L R A)
    (coeff_measurable hL hm) (fun n c => hy (active_measurable _ _ _ n c))
    (coeff_le hL hR hA hd) (fun n => (mass_sum hL hR l A n).le) ?_
  intro x ξ hξ
  obtain ⟨H⟩ := hd x
  have he (n : ℕ) (c : Cell n) :
      (y ⁻¹' active l L R n c).indicator (fun _ => coeff l L R b n c x) ξ =
      (active l L R n c).indicator (fun _ => coeff l L R b n c x) (y ξ) := by
    by_cases h : y ξ ∈ active l L R n c <;> simp [h]
  simp_rw [he]
  exact limit hL hR (hy' hξ) x H.value.continuous

theorem estimate (hL : 0 < L) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hS : MeasurableSet S) (hy : Measurable y) (hy' : MapsTo y S (box l L R))
    (hK : Measurable (Function.uncurry K)) (hi : ∀ x, IntegrableOn (K x) S)
    (hb : ∀ E : Set X, MeasurableSet E → E ⊆ S →
      eLpNorm (fun x => ∫ ξ in E, K x ξ) 2 volume ≤ ENNReal.ofReal M)
    (hm : Measurable (Function.uncurry b)) (hd : ∀ x, Nonempty (Bounds l L R A (b x))) :
    eLpNorm (fun x => ∫ ξ in S, K x ξ * b x (y ξ)) 2 volume ≤
      ENNReal.ofReal (4 * (1+L) * (1+R)^2 * A * M) :=
  estimate_slices hL hR hA hM hS hy hy' hK hi hb
    (fun _ _ => hm.comp (measurable_id.prodMk measurable_const)) hd

private theorem measurable_indicator {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [Zero F] {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : Measurable (s.restrict f)) : Measurable (s.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hs
  · have h : s.restrict (s.indicator f) = s.restrict f :=
      funext fun x => indicator_of_mem x.property _
    exact h.symm ▸ hf
  · have h : (sᶜ).restrict (s.indicator f) = fun _ => 0 :=
      funext fun x => indicator_of_notMem x.property _
    rw [h]
    exact measurable_const

/-- Borel hypotheses on the spectral set and parameter domain alone.
The integrals use any chosen values outside these sets. -/
theorem estimate_restricted (hL : 0 < L) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hS : MeasurableSet S) (hy : Measurable (S.restrict y)) (hy' : MapsTo y S (box l L R))
    (hK : Measurable (fun z : X × S => K z.1 z.2.val)) (hi : ∀ x, IntegrableOn (K x) S)
    (hb : ∀ E : Set X, MeasurableSet E → E ⊆ S →
      eLpNorm (fun x => ∫ ξ in E, K x ξ) 2 volume ≤ ENNReal.ofReal M)
    (hm : Measurable (fun z : X × box l L R => b z.1 z.2.val))
    (hd : ∀ x, Nonempty (Bounds l L R A (b x))) :
    eLpNorm (fun x => ∫ ξ in S, K x ξ * b x (y ξ)) 2 volume ≤
      ENNReal.ofReal (4 * (1+L) * (1+R)^2 * A * M) := by
  let G := fun x => S.indicator (K x)
  have he : Measurable (Function.uncurry G) := by
    let V : Set (X × X) := Prod.snd ⁻¹' S
    have hv : MeasurableSet V := measurable_snd hS
    have hg : Function.uncurry G = V.indicator (Function.uncurry K) := by
      funext z
      by_cases h : z.2 ∈ S <;> simp [G,V,Function.uncurry,h]
    rw [hg]
    exact measurable_indicator hv (hK.comp
      ((measurable_subtype_coe.fst).prodMk (measurable_subtype_coe.snd.subtype_mk
        (h := fun z : V => show z.val.2 ∈ S from z.property))))
  have hu : MapsTo (S.indicator y) S (box l L R) :=
    fun ξ hξ => by rw [indicator_of_mem hξ]; exact hy' hξ
  have hb' (E : Set X) (hE : MeasurableSet E) (hes : E ⊆ S) :
      eLpNorm (fun x => ∫ ξ in E, G x ξ) 2 volume ≤ ENNReal.ofReal M := by
    simpa only [G,setIntegral_indicator hS,inter_eq_left.mpr hes] using! (show
      eLpNorm (fun x => ∫ ξ in E ∩ S, K x ξ) 2 volume ≤ ENNReal.ofReal M from
        hb _ (hE.inter hS) inter_subset_right)
  have hm' (u : Point) (hu : u ∈ box l L R) : Measurable (fun x => b x u) :=
    hm.comp (measurable_id.prodMk (measurable_const (a := (⟨u,hu⟩ : box l L R))))
  have hv := estimate_slices hL hR hA hM hS (measurable_indicator hS hy) hu he
    (fun x => (hi x).indicator hS) hb' hm' hd
  refine le_trans (le_of_eq ?_) hv
  apply congrArg (fun f : X → ℂ => eLpNorm f 2 volume)
  funext x
  refine setIntegral_congr_fun hS fun ξ hξ => ?_
  simp [G,hξ]

end Curvature.Initial.Rectangular
