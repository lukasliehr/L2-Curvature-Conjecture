import Curvature.Extension.Classical.Notation
import Curvature.Extension.Radial.Homogeneous

/-!
# Rescaling the Cartesian Hölder norm

The scale is fixed before differentiation. Equality on neighbourhoods
is sufficient, so an exterior representative may be used on both closed
annuli. The symmetric subspace and its inclusion into matrix arrays
give exactly the same Hölder size.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Real

namespace Curvature.Extension.Classical.Final

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : X → E} {k : X → F} {K : Set X} {m : ℕ} {R α C δ : ℝ}

def AnnulusBound (u : X → E) (k : X → F) (m : ℕ) (α C δ : ℝ) : Prop :=
  ∀ R : ℝ, 4 ≤ R →
    holderNorm shellA m α (fun y ↦ u (R • y)) +
    holderNorm shellA m α (fun y ↦ R • k (R • y)) ≤ ENNReal.ofReal (C * δ / R)

private theorem partial_iterated (hu : ContDiff ℝ ∞ u) (β : Weighted.Index) (x : X) :
    let l := Sobolev.coordinateDirections β
    classicalPartial β u x = iteratedFDeriv ℝ l.length u x l.get := by
  let l := Sobolev.coordinateDirections β
  have he := Sobolev.directional_eq_iteratedFDeriv isOpen_univ
    (hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length)).contDiffOn
    le_rfl l.get (mem_univ x)
  rw [List.ofFn_get] at he
  exact he

theorem partial_rescale (hu : ContDiff ℝ ∞ u) (hR : 0 < R)
    (β : Weighted.Index) (x : X) :
    classicalPartial β (fun y ↦ u (R • y)) x =
      R ^ Weighted.degree β • classicalPartial β u (R • x) := by
  have hc : ContDiff ℝ ∞ (fun y ↦ u (R • y)) := hu.comp (f := fun y ↦ R • y) (by fun_prop)
  rw [partial_iterated hc, partial_iterated hu, Radial.iterated_dilation _ hR,
    smul_apply, Weighted.degree]
  congr 2
  exact Sobolev.coordinateDirections_length _

theorem partial_rescale_smul (hu : ContDiff ℝ ∞ u) (hR : 0 < R)
    (β : Weighted.Index) (x : X) :
    classicalPartial β (fun y ↦ R • u (R • y)) x =
      R ^ (Weighted.degree β + 1) • classicalPartial β u (R • x) := by
  let w := fun y ↦ u (R • y)
  have hc : ContDiff ℝ ∞ w := hu.comp (f := fun y ↦ R • y) (by fun_prop)
  have hd : ContDiff ℝ ∞ (fun y ↦ R • w y) := hc.const_smul _
  have he : classicalPartial β (fun y ↦ R • w y) x = R • classicalPartial β w x := by
    rw [partial_iterated hd, partial_iterated hc,
      iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)), smul_apply]
  rw [he, show classicalPartial β w x = _ from partial_rescale hu hR β x,
    smul_smul, pow_succ', mul_comm]

private theorem partial_germ {x : X} (he : u =ᶠ[𝓝 x] v) (β : Weighted.Index) :
    classicalPartial β u x = classicalPartial β v x := by
  have h (l : List X) : Sobolev.directional l u =ᶠ[𝓝 x] Sobolev.directional l v := by
    induction l with
    | nil => exact he
    | cons w l ih =>
      rw [Sobolev.directional, Sobolev.directional]
      filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
      have h' : Sobolev.directional l u =ᶠ[𝓝 y] Sobolev.directional l v := hy
      rw [h'.fderiv_eq]
  exact (h _).eq_of_nhds

theorem holderNorm_congr (m : ℕ) (α : ℝ) (he : u =ᶠ[𝓝ˢ K] v) :
    holderNorm K m α u = holderNorm K m α v := by
  have hp (β : Weighted.Index) (x) (hx : x ∈ K) :=
    partial_germ (he.filter_mono (nhds_le_nhdsSet hx)) β
  unfold holderNorm
  congr 1
  · exact Finset.sum_congr rfl fun β _ ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦
      congrArg (‖·‖ₑ) (hp β.val x hx)
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    unfold holderSeminorm
    exact iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ by
      rw [hp β.val x hx,hp β.val y hy]

theorem holderNorm_sym (K : Set X) (m : ℕ) (α : ℝ) (u : X → Sym) (hu : ContDiff ℝ ∞ u) :
    holderNorm K m α (fun x ↦ (u x).val) = holderNorm K m α u := by
  have he (β : Weighted.Index) :
      classicalPartial β (fun x ↦ (u x).val) = fun x ↦ (classicalPartial β u x).val := by
    funext x
    change classicalPartial β (⇑Sym.subtypeL ∘ u) x = _
    rw [partial_iterated (Sym.subtypeL.contDiff.comp hu), partial_iterated hu,
      Sym.subtypeL.iteratedFDeriv_comp_left hu.contDiffAt
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
    rfl
  unfold holderNorm
  simp_rw [he]
  rfl

theorem partial_le_holderNorm {x : X} (u : X → E) (h : x ∈ K) (m : ℕ) (α : ℝ)
    (β : Weighted.JetIndex m) : ‖classicalPartial β.val u x‖ₑ ≤ holderNorm K m α u := by
  unfold holderNorm
  apply le_add_right
  apply le_trans _ (Finset.single_le_sum (f := fun a : Weighted.JetIndex m ↦
    ⨆ y ∈ K, ‖classicalPartial a.val u y‖ₑ) (fun _ _ ↦ zero_le) (Finset.mem_univ β))
  exact le_iSup₂_of_le x h le_rfl

end Curvature.Extension.Classical.Final
