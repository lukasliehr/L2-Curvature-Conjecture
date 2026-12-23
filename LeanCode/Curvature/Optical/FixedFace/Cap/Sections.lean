import Curvature.Optical.FixedFace.Cap.Slots

/-!
# Sections and components

Definition `st:fd109-1:cap-spaces`, the pairs `(F,∇_PF)` for compact smooth sections. The
components in a smooth orthonormal frame identify the compact smooth tensor fields with the compact
smooth component maps, for covariant tensors and for linear maps between two bundles. The core of
the graph therefore consists exactly of the classes of compact smooth sections and their covariant
derivatives.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedFace.Moving

open Heat.Plane (Comparable X)
open Projection (mapDeriv ten)

variable {K : ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (M : Moving E κ) (N : Moving F κ)

/-! ## Covariant tensors -/

/-- The tensor `u^{I_1} ⊗ ⋯ ⊗ u^{I_r}` of the dual frame. -/
private def dual (I : Fin r → κ) (x : X) : E [×r]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
    fun k => M.metric x (M.frame (I k) x)

private theorem dual_frame (I J : Fin r → κ) (x : X) :
    M.dual I x (fun k => M.frame (J k) x) = if I = J then 1 else 0 := by
  change ∏ k, M.metric x (M.frame (I k) x) (M.frame (J k) x) = _
  simp only [M.ortho,Fintype.prod_ite_zero,Finset.prod_const_one,funext_iff]

private theorem dual_smooth (I : Fin r → κ) : ContDiff ℝ ∞ (M.dual I) := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin r => E) (fun _ : Fin r => ℝ) ℝ
  have h : ContDiff ℝ ∞ fun x => fun k : Fin r => M.metric x (M.frame (I k) x) :=
    contDiff_pi.mpr fun k => M.smooth_metric.clm_apply (M.smooth_frame (I k))
  exact ((ContinuousMultilinearMap.contDiff L).comp h).clm_apply contDiff_const

/-- A tensor is determined by its components. -/
theorem entries_eq {T T' : X → E [×r]→L[ℝ] ℝ} {x : X} (h : M.entries T x = M.entries T' x) :
    T x = T' x := by
  refine ContinuousMultilinearMap.ext fun w => ?_
  have he (S : E [×r]→L[ℝ] ℝ) : S w = ∑ I : Fin r → κ,
      (∏ k, M.metric x (w k) (M.frame (I k) x)) • S fun k => M.frame (I k) x := by
    conv_lhs => rw [show w = fun k => ∑ i, M.metric x (w k) (M.frame i x) • M.frame i x from
      funext fun k => (M.complete x (w k)).symm]
    rw [S.map_sum]
    exact Finset.sum_congr rfl fun I _ => S.map_smul_univ _ _
  rw [he,he (T' x)]
  exact Finset.sum_congr rfl fun I _ => congrArg _ (congrArg (fun v => v I) h)

theorem entries_compact {T : X → E [×r]→L[ℝ] ℝ} (hc : HasCompactSupport T) :
    HasCompactSupport (M.entries T) :=
  HasCompactSupport.intro hc fun x hx => PiLp.ext fun I => by
    change T x _ = 0
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl

/-- The components identify the compact smooth tensor fields with the compact smooth maps. -/
theorem entries_section {G : X → EuclideanSpace ℝ (Fin r → κ)} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) :
    ∃! T : X → E [×r]→L[ℝ] ℝ, (ContDiff ℝ ∞ T ∧ HasCompactSupport T) ∧ M.entries T = G := by
  have he : (M.entries fun x => ∑ I, G x I • M.dual I x) = G := by
    refine funext fun x => PiLp.ext fun J => ?_
    change (∑ I, G x I • M.dual I x) (fun k => M.frame (J k) x) = G x J
    simp [M.dual_frame]
  refine ⟨_,⟨⟨?_,?_⟩,he⟩,fun T hT => ?_⟩
  · exact ContDiff.sum fun I _ => (contDiff_euclidean.mp hG I).smul (M.dual_smooth I)
  · refine HasCompactSupport.intro hc fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  · exact funext fun x => M.entries_eq (congrFun (hT.2.trans he.symm) x)

/-! ## Linear maps between two bundles -/

/-- The linear map `u^i ⊗ w_j` of the two frames. -/
private def dyad (i j : κ) (x : X) : E →L[ℝ] F :=
  (M.metric x (M.frame i x)).smulRight (N.frame j x)

private theorem dyad_frame (i j i' j' : κ) (x : X) :
    N.metric x (M.dyad N i j x (M.frame i' x)) (N.frame j' x) =
      if i = i' ∧ j = j' then 1 else 0 := by
  change N.metric x (M.metric x (M.frame i x) (M.frame i' x) • N.frame j x) (N.frame j' x) = _
  rw [map_smul,smul_apply,M.ortho,N.ortho,smul_eq_mul]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi,hj]

private theorem dyad_smooth (i j : κ) : ContDiff ℝ ∞ (M.dyad N i j) :=
  (M.smooth_metric.clm_apply (M.smooth_frame i)).smulRight (N.smooth_frame j)

/-- A linear map is determined by its components. -/
theorem mapEntries_eq {T T' : X → E →L[ℝ] F} {x : X}
    (h : M.mapEntries N T x = M.mapEntries N T' x) : T x = T' x := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hf (i : κ) : T x (M.frame i x) = T' x (M.frame i x) := by
    rw [← N.complete x (T x (M.frame i x)),← N.complete x (T' x (M.frame i x))]
    exact Finset.sum_congr rfl fun j _ => congrArg (· • N.frame j x)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2 → κ) => v ![i,j]) h)
  rw [← M.complete x w,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hf i]

theorem mapEntries_compact {T : X → E →L[ℝ] F} (hc : HasCompactSupport T) :
    HasCompactSupport (M.mapEntries N T) :=
  HasCompactSupport.intro hc fun x hx => PiLp.ext fun I => by
    change N.metric x (T x _) _ = 0
    rw [image_eq_zero_of_notMem_tsupport hx,zero_apply,map_zero,zero_apply]

/-- The components identify the compact smooth fields of linear maps with the compact smooth
maps. -/
theorem mapEntries_section {G : X → EuclideanSpace ℝ (Fin 2 → κ)} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) :
    ∃! T : X → E →L[ℝ] F, (ContDiff ℝ ∞ T ∧ HasCompactSupport T) ∧ M.mapEntries N T = G := by
  have he : (M.mapEntries N fun x => ∑ i, ∑ j, G x ![i,j] • M.dyad N i j x) = G := by
    refine funext fun x => PiLp.ext fun J => ?_
    change N.metric x ((∑ i, ∑ j, G x ![i,j] • M.dyad N i j x) (M.frame (J 0) x))
      (N.frame (J 1) x) = G x J
    simp only [sum_apply,smul_apply,map_sum,map_smul,M.dyad_frame N,smul_eq_mul,mul_ite,mul_one,
      mul_zero,ite_and]
    rw [Finset.sum_eq_single (J 0) (fun i _ hi => by simp [hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true,Finset.sum_ite_eq',Finset.mem_univ]
    exact congrArg (G x) (funext fun k => by fin_cases k <;> rfl)
  refine ⟨_,⟨⟨?_,?_⟩,he⟩,fun T hT => ?_⟩
  · exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_euclidean.mp hG _).smul (M.dyad_smooth N i j)
  · refine HasCompactSupport.intro hc fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  · exact funext fun x => M.mapEntries_eq N (congrFun (hT.2.trans he.symm) x)

/-! ## The core of the graph -/

variable (P : Comparable K) (e : Fin 2 → X → X) (he : ∀ a, ContDiff ℝ ∞ (e a))
    (ho : ∀ x a b, P.g x (e a x) (e b x) = if a = b then 1 else 0)

/-- The core for covariant tensors consists of the pairs `(T,∇T)` for compact smooth fields T. -/
theorem mem_covariant_core
    {w : (M.covariant P e he ho r).Sections × (M.covariant P e he ho r).Slopes} :
    w ∈ (M.covariant P e he ho r).core ↔ ∃ T : X → E [×r]→L[ℝ] ℝ, ContDiff ℝ ∞ T ∧
      HasCompactSupport T ∧ ⇑w.1 =ᵐ[P.μ] M.entries T ∧ ⇑w.2 =ᵐ[P.μ] fun x =>
        WithLp.toLp 2 fun a => WithLp.toLp 2 fun I =>
          ten M.form univ T x (e a x) fun k => M.frame (I k) x := by
  have h {T : X → E [×r]→L[ℝ] ℝ} (hT : ContDiff ℝ ∞ T) :
      (M.covariant P e he ho r).gradient (M.entries T) = fun x => WithLp.toLp 2 fun a =>
        WithLp.toLp 2 fun I => ten M.form univ T x (e a x) fun k => M.frame (I k) x :=
    funext fun x => PiLp.ext fun a => PiLp.ext fun I => M.covariant_gradient P e he ho hT x a I
  constructor
  · rintro ⟨G,hG,hc,h₁,h₂⟩
    obtain ⟨T,⟨⟨hT,hs⟩,rfl⟩,-⟩ := M.entries_section hG hc
    exact ⟨T,hT,hs,h₁,h hT ▸ h₂⟩
  · rintro ⟨T,hT,hs,h₁,h₂⟩
    exact ⟨_,M.entries_smooth hT,M.entries_compact hs,h₁,(h hT).symm ▸ h₂⟩

/-- The core for linear maps consists of the pairs `(T,∇T)` for compact smooth fields T. -/
theorem mem_maps_core {w : (M.maps N P e he ho).Sections × (M.maps N P e he ho).Slopes} :
    w ∈ (M.maps N P e he ho).core ↔ ∃ T : X → E →L[ℝ] F, ContDiff ℝ ∞ T ∧
      HasCompactSupport T ∧ ⇑w.1 =ᵐ[P.μ] M.mapEntries N T ∧ ⇑w.2 =ᵐ[P.μ] fun x =>
        WithLp.toLp 2 fun a => WithLp.toLp 2 fun I =>
          N.metric x (mapDeriv N.form M.form univ T x (e a x) (M.frame (I 0) x))
            (N.frame (I 1) x) := by
  have h {T : X → E →L[ℝ] F} (hT : ContDiff ℝ ∞ T) :
      (M.maps N P e he ho).gradient (M.mapEntries N T) = fun x => WithLp.toLp 2 fun a =>
        WithLp.toLp 2 fun I => N.metric x
          (mapDeriv N.form M.form univ T x (e a x) (M.frame (I 0) x)) (N.frame (I 1) x) :=
    funext fun x => PiLp.ext fun a => PiLp.ext fun I => M.maps_gradient N P e he ho hT x a I
  constructor
  · rintro ⟨G,hG,hc,h₁,h₂⟩
    obtain ⟨T,⟨⟨hT,hs⟩,rfl⟩,-⟩ := M.mapEntries_section N hG hc
    exact ⟨T,hT,hs,h₁,h hT ▸ h₂⟩
  · rintro ⟨T,hT,hs,h₁,h₂⟩
    exact ⟨_,M.mapEntries_smooth N hT,M.mapEntries_compact N hs,h₁,(h hT).symm ▸ h₂⟩

end Curvature.Optical.FixedFace.Moving
