import Curvature.Geometry.NormalLapse.Basic
import Curvature.Optical.TimeLocalInverse

/-!
# Coordinates on every leaf of a normal product

Let three smooth functions be given on a normal product whose differentials have no common spatial
kernel. Then the map which assigns to a point its time and the three values has a smooth local
inverse, up to the time faces. The inverse extends smoothly through the faces, since the product
and the functions do. This is step 2 of `st:short-null:fixed:charts`, where the functions are the
components of the optical map.
-/

open Set Manifold Module IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse.Product

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {X : ℝ × N → M} [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]

/-- The local inverse of `p ↦ (t p,φ p)` by an open extension in a chart. -/
theorem joint_inverse (P : Product (V := V) I g J t X) {φ : Fin 3 → M → ℝ}
    (hφ : ∀ i, SmoothScalar I (φ i))
    (hi : ∀ p (v : TangentSpace I p), mvfderiv I t p v = 0 →
      (∀ i, mvfderiv I (φ i) p v = 0) → v = 0)
    {p a : M} (ha : p ∈ (extChartAt I a).source) :
    ∃ (G : ℝ × (Fin 3 → ℝ) → E) (D : Set (ℝ × (Fin 3 → ℝ))), IsOpen D ∧
      (t p,fun i => φ i p) ∈ D ∧ ContDiffOn ℝ ∞ G D ∧
      ∀ w ∈ D, w.1 ∈ J.carrier → ∃ q ∈ (extChartAt I a).source,
        t q = w.1 ∧ (∀ i, φ i q = w.2 i) ∧ G w = extChartAt I a q := by
  obtain ⟨⟨s,x⟩,rfl⟩ := P.onto p
  letI : FiniteDimensional ℝ V := finite_of_finrank_pos (by rw [P.spatial]; norm_num)
  let χ := chartAt V x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨R,hR⟩ := P.chart χ (chart_mem_maximalAtlas x) s s.property x hx a ha
  choose τ U hτ using fun i => hφ i _ a ha
  obtain ⟨c,C,hc⟩ := P.clock _ a ha
  let ψ : (Fin 3 → ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by rw [P.spatial]; simp)
  let A : ℝ × (Fin 3 → ℝ) → ℝ × V := fun q => (q.1,ψ q.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk (ψ.contDiff.comp contDiff_snd)
  let W₀ : Set (ℝ × (Fin 3 → ℝ)) := A ⁻¹' (R.D ∩ univ ×ˢ χ.target)
  have hW₀ : IsOpen W₀ :=
    (R.isOpen.inter (isOpen_univ.prod χ.open_target)).preimage hA.continuous
  let f : ℝ × (Fin 3 → ℝ) → E := R.f ∘ A
  have hf : ContDiffOn ℝ ∞ f W₀ := R.smooth.comp hA.contDiffOn
    fun q (hq : q ∈ W₀) => (hq.1 : A q ∈ R.D)
  let W := W₀ ∩ f ⁻¹' ⋂ i, U i
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hW₀
    (isOpen_iInter_of_finite fun i => (hτ i).isOpen)
  let G : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun q i => τ i (f q)
  have hG : ContDiffOn ℝ ∞ G W := contDiffOn_pi.mpr fun i =>
    (hτ i).smooth.comp (hf.mono inter_subset_left) fun q hq => mem_iInter.mp hq.2 i
  let q₀ : ℝ × (Fin 3 → ℝ) := (s,ψ.symm (χ x))
  have hA₀ : A q₀ = ((s:ℝ),χ x) := Prod.ext rfl (ψ.apply_symm_apply _)
  have hf₀ : f q₀ = extChartAt I a (X (s,x)) := by
    change R.f (A q₀) = _
    rw [hA₀]
    exact R.agrees s s.property x hx hR
  have hq₀ : q₀ ∈ W := by
    refine ⟨?_,mem_iInter.mpr fun i => ?_⟩
    · change A q₀ ∈ R.D ∩ univ ×ˢ χ.target
      rw [hA₀]
      exact ⟨hR,mem_univ _,χ.map_source hx⟩
    · rw [hf₀]
      exact (hτ i).mem
  have hinv : (fderiv ℝ (fun y => G (q₀.1,y)) q₀.2).IsInvertible := by
    let ℓ : (Fin 3 → ℝ) →L[ℝ] E := (fderiv ℝ R.f ((s:ℝ),χ x)).comp
      ((ContinuousLinearMap.inr ℝ ℝ V).comp (ψ : (Fin 3 → ℝ) →L[ℝ] V))
    have hj : HasFDerivAt (fun y => f (q₀.1,y)) ℓ q₀.2 := by
      have h₁ : HasFDerivAt R.f (fderiv ℝ R.f ((s:ℝ),χ x)) (A (q₀.1,q₀.2)) := by
        rw [show A (q₀.1,q₀.2) = ((s:ℝ),χ x) from hA₀]
        exact ((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).differentiableAt (by simp)).hasFDerivAt
      have h₂ : HasFDerivAt (fun y => A (q₀.1,y))
          ((ContinuousLinearMap.inr ℝ ℝ V).comp (ψ : (Fin 3 → ℝ) →L[ℝ] V)) q₀.2 := by
        refine ((hasFDerivAt_const q₀.1 q₀.2).prodMk ψ.hasFDerivAt).congr_fderiv ?_
        ext <;> simp
      exact h₁.comp q₀.2 h₂
    have hv (w : Fin 3 → ℝ) : ∃ v : TangentSpace I (X (s,x)), chartD I a _ v = ℓ w :=
      ⟨_,(chartD_invertible I ha).self_apply_inverse _⟩
    -- the derivative of a scalar along the leaf in terms of its extension
    have hd {u : M → ℝ} {ν : E → ℝ} {B : Set E}
        (hν : ScalarRepresentative I u a (X (s,x)) ν B) (w : Fin 3 → ℝ)
        (v : TangentSpace I (X (s,x))) (hv : chartD I a _ v = ℓ w) :
        fderiv ℝ (fun y => ν (f (q₀.1,y))) q₀.2 w = mvfderiv I u (X (s,x)) v := by
      have h₁ : HasFDerivAt ν (fderiv ℝ ν (extChartAt I a (X (s,x)))) (f (q₀.1,q₀.2)) := by
        rw [show f (q₀.1,q₀.2) = _ from hf₀]
        exact ((hν.smooth.contDiffAt (hν.isOpen.mem_nhds hν.mem)).differentiableAt
          (by simp)).hasFDerivAt
      have h₂ : HasFDerivAt (fun y => ν (f (q₀.1,y)))
          ((fderiv ℝ ν (extChartAt I a (X (s,x)))).comp ℓ) q₀.2 := h₁.comp q₀.2 hj
      rw [h₂.fderiv,hν.deriv ha hν.mem]
      exact congrArg (fderiv ℝ ν (extChartAt I a (X (s,x)))) hv.symm
    have hGd : HasFDerivAt (fun y => G (q₀.1,y)) (fderiv ℝ (fun y => G (q₀.1,y)) q₀.2) q₀.2 := by
      have h₁ : ContDiffAt ℝ ∞ (fun y => G (q₀.1,y)) q₀.2 :=
        (hG.contDiffAt (hW.mem_nhds hq₀)).comp q₀.2 (contDiffAt_const.prodMk contDiffAt_id)
      exact (h₁.differentiableAt (by simp)).hasFDerivAt
    have hinj : Function.Injective (fderiv ℝ (fun y => G (q₀.1,y)) q₀.2) := by
      refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
      obtain ⟨v,hvw⟩ := hv w
      have hcomp (i) : fderiv ℝ (fun y => τ i (f (q₀.1,y))) q₀.2 w = 0 := by
        have h₁ : HasFDerivAt (fun y => τ i (f (q₀.1,y)))
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
              (fderiv ℝ (fun y => G (q₀.1,y)) q₀.2)) q₀.2 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp q₀.2 hGd
        rw [h₁.fderiv,ContinuousLinearMap.comp_apply,hw,map_zero]
      have ht₀ : mvfderiv I t (X (s,x)) v = 0 := by
        rw [← hd hc w v hvw]
        have he : (fun y => c (f (q₀.1,y))) =ᶠ[𝓝 q₀.2] fun _ => (s:ℝ) := by
          have hn : Continuous fun y : Fin 3 → ℝ => (q₀.1,y) :=
            continuous_const.prodMk continuous_id
          filter_upwards [hn.continuousAt.preimage_mem_nhds (hW.mem_nhds hq₀),
            hj.continuousAt.preimage_mem_nhds (hc.isOpen.mem_nhds (by
              rw [show f (q₀.1,q₀.2) = _ from hf₀]
              exact hc.mem))] with y hy hC
          have hy₁ : ψ y ∈ χ.target := hy.1.2.2
          have hy₂ : ((s:ℝ),χ (χ.symm (ψ y))) ∈ R.D := by
            rw [χ.right_inv hy₁]
            exact hy.1.1
          have hy₃ := R.agrees s s.property _ (χ.map_target hy₁) hy₂
          have hy₄ := R.maps s s.property _ (χ.map_target hy₁) hy₂
          rw [χ.right_inv hy₁] at hy₃
          have hy₅ : f (q₀.1,y) = extChartAt I a (X (s,χ.symm (ψ y))) := hy₃
          have hC' : f (q₀.1,y) ∈ C := hC
          rw [hy₅] at hC' ⊢
          rw [hc.agrees _ hy₄ hC']
          exact P.level s s.property _
        rw [he.fderiv_eq,fderiv_fun_const]
        rfl
      have hv₀ := hi _ v ht₀ fun i => (hd (hτ i) w v hvw).symm.trans (hcomp i)
      rw [hv₀,map_zero] at hvw
      have h₃ := (R.invertible ((s:ℝ),χ x) ⟨⟨s.property,χ.map_source hx⟩,hR⟩).injective
        (hvw.symm.trans (map_zero _).symm)
      exact ψ.map_eq_zero_iff.mp (congrArg Prod.snd h₃)
    let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ (fun y => G (q₀.1,y)) q₀.2).toLinearMap hinj
    exact ⟨L.toContinuousLinearEquiv,by ext; rfl⟩
  obtain ⟨e,he,hs,hsub,ht,-,hsm,h1,-⟩ := Optical.time_local_inverse (J := J.carrier) (F := G) hW
    ⟨hq₀,s.property,mem_univ _⟩ hG (fun _ _ => rfl) hinv
  refine ⟨fun w => f (e.symm w),e.target,e.open_target,?_,
    hf.comp hsm fun w hw => (hsub (e.map_target hw)).1,fun w hw hJ => ?_⟩
  · have h : (t (X (s,x)),fun i => φ i (X (s,x))) = (q₀.1,G q₀) := by
      refine Prod.ext (P.level s s.property x) (funext fun i => ?_)
      change _ = τ i (f q₀)
      rw [hf₀]
      exact ((hτ i).agrees _ ha (hτ i).mem).symm
    rw [h]
    exact ht
  · set q := e.symm w with hq
    have hqs : q ∈ W := hsub (e.map_target hw)
    have hqe : (q.1,G q) = w := by
      rw [← e.right_inv hw,he]
    have hqJ : q.1 ∈ J.carrier := by rw [h1 w hw]; exact hJ
    have hx' : χ.symm (ψ q.2) ∈ χ.source := χ.map_target hqs.1.2.2
    have hD : (q.1,χ (χ.symm (ψ q.2))) ∈ R.D := by
      rw [χ.right_inv hqs.1.2.2]
      exact hqs.1.1
    have hm := R.maps q.1 hqJ _ hx' hD
    have hg := R.agrees q.1 hqJ _ hx' hD
    rw [χ.right_inv hqs.1.2.2] at hg
    refine ⟨X (q.1,χ.symm (ψ q.2)),hm,(P.level _ hqJ _).trans (h1 w hw),fun i => ?_,hg⟩
    have hU : extChartAt I a (X (q.1,χ.symm (ψ q.2))) ∈ U i := by
      rw [← hg]
      exact mem_iInter.mp hqs.2 i
    rw [← (hτ i).agrees _ hm hU,← hg]
    have hq₂ : G q = w.2 := (Prod.ext_iff.mp hqe).2
    exact congrFun hq₂ i

end Curvature.NormalLapse.Product
