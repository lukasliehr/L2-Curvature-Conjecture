import Curvature.Geometry.NormalLapse.Basic

/-!
# Smooth zero-shift extensions through the faces

For `st:a30-smooth-trace:normal-lapse`, form the spatial and temporal
blocks of the smooth open pullback. Retain the blocks separately, so
the extension has zero shift even outside the physical side. Positivity
of the spatial block persists by local congruence of symmetric forms.
-/

open Filter Module Set
open scoped ContDiff Topology Real
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def spatialBlock (A : Form (ℝ × V)) : Form V :=
  ((spaceL V).precomp ℝ).comp (A.comp (spaceL V))

theorem spatialBlock_apply (A : Form (ℝ × V)) (v w : V) :
    spatialBlock A v w = A (space v) (space w) := rfl

def diagonalBlock (c : ℝ) (B : Form V) : Form (ℝ × V) :=
  let L := ContinuousLinearMap.fst ℝ ℝ V
  let R := ContinuousLinearMap.snd ℝ ℝ V
  c • (L.smulRight L) + (R.precomp ℝ).comp (B.comp R)

theorem diagonalBlock_apply (c : ℝ) (B : Form V) (u v : ℝ × V) :
    diagonalBlock c B u v = c * u.1 * v.1 + B u.2 v.2 := by rw [mul_assoc]; rfl

variable [FiniteDimensional ℝ V] {U : Set (ℝ × V)} {z : ℝ × V}

theorem diagonal_invertible {c : ℝ} (hc : c < 0) {B : Form V} (hi : B.IsInvertible) :
    (diagonalBlock c B).IsInvertible := by
  apply Form.invertible_of_injective
  intro u v huv
  have ht := DFunLike.congr_fun huv (time V)
  simp only [diagonalBlock_apply,time,mul_one,map_zero,add_zero] at ht
  refine Prod.ext (mul_left_cancel₀ hc.ne ht) (hi.injective ?_)
  ext w
  have hs := DFunLike.congr_fun huv (space w)
  simpa only [diagonalBlock_apply,space,mul_zero,zero_add] using hs

theorem positive_near {A : ℝ × V → Form V} (ho : IsOpen U) (hz : z ∈ U)
    (hc : ContinuousOn A U) (hs : ∀ y ∈ U, ∀ v w, A y v w = A y w v)
    (hp : ∀ v, v ≠ 0 → 0 < A z v v) :
    ∀ᶠ y in 𝓝 z, (A y).IsInvertible ∧ ∀ v, v ≠ 0 → 0 < A y v v := by
  have hi : (A z).IsInvertible := by
    apply Form.invertible_of_injective
    intro u v h
    by_contra hn
    have hu := hp (u-v) (sub_ne_zero.mpr hn)
    rw [map_sub (A z),h,sub_self,zero_apply] at hu
    exact lt_irrefl _ hu
  have hh := (hc.continuousAt (ho.mem_nhds hz)).eventually
    (Form.eventually_congruent hi (hs _ hz))
  filter_upwards [hh,ho.mem_nhds hz] with y hy hy'
  obtain ⟨P,hP⟩ := hy.2 (hs _ hy')
  exact ⟨hy.1,fun v hv => (hP v v).symm ▸ hp _ ((map_ne_zero_iff _ P.injective).mpr hv)⟩

def timeBlock (A : Form (ℝ × V)) := A (time V) (time V)

theorem extend_block {A : ℝ × V → Form (ℝ × V)} (ho : IsOpen U) (hz : z ∈ U)
    (ha : ContDiffOn ℝ ∞ A U) (hs : ∀ y ∈ U, ∀ v w, A y v w = A y w v)
    (ht : timeBlock (A z) < 0) (hp : ∀ v, v ≠ 0 → 0 < spatialBlock (A z) v v) :
    ∃ W ⊆ U, z ∈ W ∧ NormalFoliation.Block W (fun y => √(-timeBlock (A y)))
      (fun y => spatialBlock (A y))
      (fun y => diagonalBlock (timeBlock (A y)) (spatialBlock (A y))) := by
  let h := fun y => spatialBlock (A y)
  let c := fun y => timeBlock (A y)
  have hc : ContDiffOn ℝ ∞ c U :=
    (ha.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hh : ContDiffOn ℝ ∞ h U := by
    have he : ContDiffOn ℝ ∞ (fun _ : ℝ × V => (spaceL V).precomp ℝ
        (τ := RingHom.id ℝ)) U := contDiffOn_const
    exact he.clm_comp (ha.clm_comp contDiffOn_const)
  have hsym (y) (hy : y ∈ U) (v w) : h y v w = h y w v := hs y hy _ _
  have hn := positive_near ho hz hh.continuousOn hsym hp
  have hn' := (hc.continuousOn.continuousAt (ho.mem_nhds hz)).eventually (gt_mem_nhds ht)
  obtain ⟨W,hw,hw',hz'⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hz) (inter_mem hn hn'))
  have hsub : W ⊆ U := hw.trans inter_subset_left
  have hneg (y) (hy : y ∈ W) : c y < 0 := (hw hy).2.2
  have hsqrt (y) (hy : y ∈ W) : 0 < -c y := neg_pos.mpr (hneg _ hy)
  refine ⟨W,hsub,hz',⟨hw',?_,?_,fun y hy => diagonal_invertible (hneg y hy) (hw hy).2.1.1⟩,
    ((hc.mono hsub).neg.sqrt fun y hy => (hsqrt y hy).ne'),
    fun y hy => Real.sqrt_pos.mpr (hsqrt y hy),hh.mono hsub,fun _ hy => (hw hy).2.1.2,?_⟩
  · apply (Atlas.smooth_entries_iff (finBasis ℝ (ℝ × V))).mp
    intro i j
    simp only [diagonalBlock_apply]
    exact (((hc.mono hsub).mul contDiffOn_const).mul contDiffOn_const).add
      (((hh.mono hsub).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  · intro y hy v w
    rw [diagonalBlock_apply,diagonalBlock_apply,mul_right_comm,hsym _ (hsub hy)]
  · intro y hy v w
    rw [diagonalBlock_apply,Real.sq_sqrt (hsqrt _ hy).le,neg_neg]

end Curvature.NormalLapse
