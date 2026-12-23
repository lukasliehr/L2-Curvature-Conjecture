import Curvature.Coulomb.Window.Seeley
import Curvature.Calculus.ClosedFlow.Extensions
import Curvature.Optical.Slab.Basic
import Curvature.Analysis.MixedProduct.Open
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth extensions at time endpoints

Lemma `st:fb042-1:smooth-cap`. A function on `[a,b] × U` which is smooth in the interior and
whose mixed partials extend continuously to the closed slab is smooth on it. Near each point,
both time faces included, it is the restriction of a smooth function on an open set. At a face
multiply by a time cutoff and use the extension by the series of time dilations.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Coulomb.Window

open Mixed (derivs word)
open Sobolev (MultiIndex multiplicity)

namespace Cap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The extension at the time `0`. -/
theorem at_zero {c : ℝ} (hc : 0 < c) {U : Set E} (hU : IsOpen U) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 c ×ˢ U)) {x : E} (hx : x ∈ U) :
    ∃ r > 0, ∃ G : ℝ × E → F, ContDiffOn ℝ ∞ G (univ ×ˢ ball x r) ∧
      EqOn G f (Ico 0 (c/3) ×ˢ ball x r) := by
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let D : Set (ℝ × E) := Ici 0 ×ˢ U
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn
  let χ : ℝ × E → ℝ := fun q => Real.smoothTransition (2 - 3 * q.1 / c)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_fst).div_const c))
  let H : ℝ × E → F := fun q => χ q • f q
  have hz (q : ℝ × E) (hq : 2*c/3 < q.1) : H =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with y hy
    change Real.smoothTransition (2 - 3 * y.1 / c) • f y = 0
    rw [Real.smoothTransition.zero_of_nonpos,zero_smul]
    have hy' : 2*c/3 < y.1 := hy
    rw [sub_nonpos,le_div_iff₀ hc]
    linarith
  have hH : ContDiffOn ℝ ∞ H D := by
    intro q hq
    rcases lt_or_ge q.1 c with h | h
    · refine ContDiffWithinAt.mono_of_mem_nhdsWithin
        (hχ.contDiffAt.contDiffWithinAt.smul (hf q ⟨⟨hq.1,h.le⟩,hq.2⟩)) ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually (gt_mem_nhds h))] with y hy hy'
      exact ⟨⟨hy.1,(show y.1 < c from hy').le⟩,hy.2⟩
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (hz q (lt_of_lt_of_le (by linarith) h))).contDiffWithinAt
  have hP := hH.ftaylorSeriesWithin hD
  have hi : Ici (0:ℝ) ×ˢ ball x r ⊆ D := prod_mono Subset.rfl (ball_subset_closedBall.trans hB)
  obtain ⟨G,hG,he⟩ := exists_extension isOpen_ball (hP.mono hi) fun m => by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x r)).exists_bound_of_continuousOn
      ((hP.cont m (mod_cast le_top)).mono
        (prod_mono (Icc_subset_Ici_self : Icc 0 c ⊆ Ici 0) hB))
    refine ⟨max C 0,fun q hq => ?_⟩
    rcases le_or_gt q.1 c with h | h
    · exact (hC q ⟨⟨hq.1,h⟩,ball_subset_closedBall hq.2⟩).trans (le_max_left _ _)
    · have h' := hz q (lt_trans (by linarith) h)
      have h₀ : ftaylorSeriesWithin ℝ H D q m = 0 := by
        change iteratedFDerivWithin ℝ m H D q = 0
        rw [(h'.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h'.eq_of_nhds m]
        exact congrFun iteratedFDerivWithin_fun_zero q
      rw [h₀,norm_zero]
      exact le_max_right _ _
  refine ⟨r,hr,G,hG,fun q hq => ?_⟩
  rw [he ⟨hq.1.1,hq.2⟩]
  change Real.smoothTransition (2 - 3 * q.1 / c) • f q = f q
  have h : q.1 < c/3 := hq.1.2
  rw [Real.smoothTransition.one_of_one_le,one_smul]
  rw [le_sub_comm,div_le_iff₀ hc]
  linarith

/-- A translated or reflected endpoint. -/
theorem at_face {a b s e : ℝ} (hab : a < b) (he : e * e = 1)
    (hm : ∀ t ∈ Icc 0 (b-a), s + e*t ∈ Icc a b) (hm' : ∀ t ∈ Icc a b, 0 ≤ e*(t-s))
    {U : Set E} (hU : IsOpen U) {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ U))
    {x : E} (hx : x ∈ U) : Optical.Slab.Germ (Icc a b) f (s,x) := by
  have hc : 0 < b - a := sub_pos.mpr hab
  let A : ℝ × E → ℝ × E := fun q => (s + e*q.1,q.2)
  let B : ℝ × E → ℝ × E := fun q => (e*(q.1-s),q.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    contDiff_snd
  have hB : ContDiff ℝ ∞ B := (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
    contDiff_snd
  have hAB (q) : A (B q) = q := by
    refine Prod.ext ?_ rfl
    change s + e*(e*(q.1-s)) = q.1
    rw [← mul_assoc,he]
    ring
  obtain ⟨r,hr,G,hG,hE⟩ := at_zero hc hU (f := f ∘ A)
    (hf.comp hA.contDiffOn fun q hq => ⟨hm q.1 hq.1,hq.2⟩) hx
  refine ⟨B ⁻¹' (Iio ((b-a)/3) ×ˢ ball x r),G ∘ B,
    (isOpen_Iio.prod isOpen_ball).preimage hB.continuous,⟨?_,mem_ball_self hr⟩,
    hG.comp hB.contDiffOn fun q hq => ⟨mem_univ _,hq.2⟩,?_⟩
  · change e*(s-s) < (b-a)/3
    rw [sub_self,mul_zero]
    positivity
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (((isOpen_Iio.prod isOpen_ball).preimage hB.continuous).mem_nhds
        (show (s,x) ∈ B ⁻¹' (Iio ((b-a)/3) ×ˢ ball x r) from ⟨by
          change e*(s-s) < (b-a)/3
          rw [sub_self,mul_zero]
          positivity,mem_ball_self hr⟩))] with q hq hq'
    refine (hE ⟨⟨hm' q.1 hq.1,hq'.1⟩,hq'.2⟩).trans ?_
    change f (A (B q)) = f q
    rw [hAB]

/-- A smooth function on a closed slab over an open set has local smooth extensions. -/
theorem germ {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ U)) {z : ℝ × E} (hz : z ∈ Icc a b ×ˢ U) :
    Optical.Slab.Germ (Icc a b) f z := by
  obtain ⟨t,x⟩ := z
  rcases hz.1.1.eq_or_lt with h | h
  · obtain rfl : a = t := h
    refine at_face (e := 1) hab (one_mul 1) (fun t ht => ?_) (fun t ht => ?_) hU hf hz.2
    · exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · linarith [ht.1]
  rcases hz.1.2.eq_or_lt with h' | h'
  · obtain rfl : t = b := h'
    refine at_face (e := -1) hab (by norm_num) (fun s hs => ?_) (fun s hs => ?_) hU hf hz.2
    · exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
    · linarith [hs.2]
  · exact ⟨Ioo a b ×ˢ U,f,isOpen_Ioo.prod hU,⟨⟨h,h'⟩,hz.2⟩,
      hf.mono (prod_mono Ioo_subset_Icc_self Subset.rfl),Eventually.of_forall fun _ => rfl⟩

end Cap

section Partials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

/-- The directions `∂_t,∂_1,…,∂_d` of `ℝ × ℝᵈ`. -/
def directions (d : ℕ) : Fin (d+1) → ℝ × EuclideanSpace ℝ (Fin d) :=
  Fin.cons (1,0) fun i => (0,EuclideanSpace.single i 1)

/-- The coordinates of `ℝ × ℝᵈ`. -/
def coordinates (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun p := Fin.cons p.1 fun i => p.2 i
  invFun v := (v 0,WithLp.toLp 2 fun i => v i.succ)
  map_add' p q := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  map_smul' c p := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  left_inv p := rfl
  right_inv v := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i

def basis (d : ℕ) : Module.Basis (Fin (d+1)) ℝ (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Module.Basis.ofEquivFun (coordinates d)

theorem basis_apply (i : Fin (d+1)) : basis d i = directions d i := by
  apply (coordinates d).injective
  rw [basis,Module.Basis.coe_ofEquivFun,LinearEquiv.apply_symm_apply]
  funext j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact Pi.single_eq_same _ _
  · exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
  · exact Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
  · change (Pi.single i.succ 1 : Fin (d+1) → ℝ) j.succ = (EuclideanSpace.single i (1:ℝ)) j
    rw [Pi.single_apply,PiLp.single_apply]
    simp only [Fin.succ_inj]

/-- Continuous extensions of the entries give one of the multilinear derivative. -/
theorem extend_entries {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (e : Module.Basis ι ℝ Y) {n : ℕ} {S W : Set Y}
    {T : Y → Y [×n]→L[ℝ] F}
    (h : ∀ σ : Fin n → ι, ∃ g : Y → F, ContinuousOn g S ∧ EqOn g (fun y => T y (e ∘ σ)) W) :
    ∃ g : Y → Y [×n]→L[ℝ] F, ContinuousOn g S ∧ EqOn g T W := by
  classical
  choose g hg he using h
  let c (i : ι) : Y →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  let M (σ : Fin n → ι) : Y [×n]→L[ℝ] ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap fun i => c (σ i)
  let L (σ : Fin n → ι) : F →L[ℝ] Y [×n]→L[ℝ] F :=
    ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => Y) F (M σ)
  refine ⟨fun y => ∑ σ, L σ (g σ y),
    continuousOn_finsetSum _ fun σ _ => (L σ).continuous.comp_continuousOn (hg σ),fun y hy => ?_⟩
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ => e) fun τ => ?_
  have h₁ (σ : Fin n → ι) : L σ (g σ y) (fun i => e (τ i)) = if σ = τ then g τ y else 0 := by
    have h₂ : L σ (g σ y) (fun i => e (τ i)) = (∏ i, e.coord (σ i) (e (τ i))) • g σ y := rfl
    have h₃ (i : Fin n) : e.coord (σ i) (e (τ i)) = if σ i = τ i then 1 else 0 := by
      rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [h₂,Finset.prod_congr rfl fun i _ => h₃ i]
    by_cases h : σ = τ
    · subst h
      simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),zero_smul]
  change (∑ σ, L σ (g σ y)) (fun i => e (τ i)) = T y (fun i => e (τ i))
  rw [_root_.sum_apply,Finset.sum_congr rfl fun σ _ => h₁ σ,
    Finset.sum_ite_eq' Finset.univ τ,if_pos (Finset.mem_univ τ)]
  exact he τ hy

variable [CompleteSpace F]

/-- A function on `[a,b] × U` which is smooth in the interior and has continuous extensions of
all partials `∂_t^q∂_x^α` is smooth up to the time faces. Near each point of the closed slab it
is the restriction of a smooth function on an open set. -/
theorem smooth_cap {a b : ℝ} (hab : a < b) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ ∞ f (Ioo a b ×ˢ U))
    (h₀ : ContinuousOn f (Icc a b ×ˢ U))
    (hp : ∀ α : MultiIndex (d+1), ∃ g, ContinuousOn g (Icc a b ×ˢ U) ∧
      EqOn g (derivs (directions d) α f) (Ioo a b ×ˢ U)) :
    ContDiffOn ℝ ∞ f (Icc a b ×ˢ U) ∧
      ∀ z ∈ Icc a b ×ˢ U, Optical.Slab.Germ (Icc a b) f z := by
  have ho : IsOpen (Ioo a b ×ˢ U) := isOpen_Ioo.prod hU
  have h : ContDiffOn ℝ ∞ f (Icc a b ×ˢ U) := by
    refine Calculus.ClosedFlow.smooth_of_extensions hab hU h₀ hf fun j => ?_
    refine extend_entries (basis d) fun σ => ?_
    obtain ⟨g,hg,he⟩ := hp (multiplicity (List.ofFn σ))
    refine ⟨g,hg,fun y hy => (he hy).trans ?_⟩
    have hj : ContDiffOn ℝ (j+1 : ℕ) f (Ioo a b ×ˢ U) := hf.of_le (mod_cast le_top)
    have h₁ := Sobolev.directional_eq_iteratedFDeriv ho hj le_rfl (directions d ∘ σ) hy
    have h₂ : (basis d) ∘ σ = directions d ∘ σ := funext fun i => basis_apply _
    rw [h₂]
    refine Eq.trans ?_ h₁
    have h₃ : (word (multiplicity (List.ofFn σ))).Perm (List.ofFn σ) :=
      List.perm_iff_count.mpr fun i => congrFun (Mixed.multiplicity_word _) i
    rw [← List.map_ofFn]
    exact Sobolev.directional_perm ho hj (by rw [List.length_map,h₃.length_eq,List.length_ofFn])
      (h₃.map _) hy
  exact ⟨h,fun z hz => Cap.germ hab hU h hz⟩

end Partials

end Curvature.Coulomb.Window
