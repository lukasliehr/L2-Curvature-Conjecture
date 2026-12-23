import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.PhaseSlab.Calculus.Normal
import Curvature.Optical.PhaseSlab.Expansion
import Curvature.Optical.PhaseSlab.MetricRule

/-!
# The wave operator of the phase

For `st:fd115-1:ordinary`. The outgoing derivative of the null lapse is `Lb = -bd`. The covariant
Hessian of a phase with `du = -b⁻¹g(L,·)` is `-X(b⁻¹)g(L,Y) - b⁻¹g(D_XL,Y)`. In the frame
`T,e₁,e₂,N` the T and N terms cancel by `Lb = -bd`, and the screen terms give `□u = -b⁻¹τ`.
-/

open Finset IsManifold Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form Lin)
open PhaseSlab (amplitude)
open Slab (side coord)
open SlabCalculus (metricTrace metricTrace_eq metricTrace_basis ofNormal box)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- `Lb = -bd` on the closed slab. -/
theorem outgoing_lapse (P : SpherePhase D) (θ : Sphere) {p : ℝ × Space} (hp : p.1 ∈ J.carrier) :
    diff J (fun q => P.b q θ) p (P.L p θ) = -(P.b p θ * (P.jet p θ).d) := by
  rw [diff_b hp (mem_univ θ),L_at hp (mem_univ θ),b_at hp (mem_univ θ),jet_at hp (mem_univ θ)]
  exact LocalOptics.transport_b (mem_point hp (mem_univ θ))

/-- The differential in the global chart. -/
theorem diff_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × Space → F)
    (p : ℝ × Space) : diff (E := Space) J f p = fderivWithin ℝ f (side J.carrier Space) p := rfl

/-- The covariant Hessian on constant vectors. -/
def hessian (D : NormalSlab J Space Space) (v : ℝ × Space → ℝ) (p : ℝ × Space) (X Y : ℝ × Space) :
    ℝ := diff J (fun q => diff J v q Y) p X - diff J v p (D.cov p (fun _ => Y) X)

/-- The wave operator in an orthonormal basis with first vector timelike. -/
theorem box_basis {v : ℝ × Space → ℝ} (hv : ContDiffOn ℝ ∞ v (side J.carrier Space))
    {p : ℝ × Space} (hp : p.1 ∈ J.carrier) (b : Basis (Fin 4) ℝ (ℝ × Space)) {ε : Fin 4 → ℝ}
    (hε : ∀ i, ε i * ε i = 1) (hb : ∀ i j, D.metric p (b i) (b j) = if i = j then ε i else 0) :
    box D v p = ∑ i, ε i * hessian D v p (b i) (b i) := by
  let χ := chartAt Space p.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas _
  have hz : p ∈ SlabCalculus.region J χ := ⟨hp,mem_univ _⟩
  have hm : (ofNormal D).inChart χ p = D.metric p :=
    (SlabCalculus.formIn_normal D hχ hz).trans (congrFun (metricIn_space D p.2) p)
  have hc (X Y : ℝ × Space) : (ofNormal D).connection χ p X Y = D.cov p (fun _ => Y) X := by
    rw [SlabCalculus.ofNormal_connection D hχ hz,cov_space,fderivWithin_const_apply,
      ΓIn,metricIn_space]
    exact (zero_add _).symm
  have hi : (D.metric p).IsInvertible := hm ▸ (ofNormal D).inChart_invertible hχ hz
  have hs (X Y : ℝ × Space) : D.metric p X Y = D.metric p Y X := by
    rw [← hm]
    exact (ofNormal D).inChart_symm hχ hz X Y
  have he : box D v p = metricTrace (D.metric p) b ((ofNormal D).hessian χ v p) := by
    rw [← hm]
    refine ((ofNormal D).waveIn_eq _ hχ hz v).trans ?_
    exact metricTrace_basis (hm.symm ▸ hi) (hm.symm ▸ hs) _ b _
  rw [he,metricTrace_eq hi hs]
  refine sum_congr rfl fun i _ => ?_
  have h₁ : (D.metric p).inverse (b.coord i).toContinuousLinearMap = ε i • b i := by
    have h₂ : (b.coord i).toContinuousLinearMap = D.metric p (ε i • b i) := by
      refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
      change b.coord i (b j) = D.metric p (ε i • b i) (b j)
      rw [map_smul,smul_apply,hb,Basis.coord_apply,b.repr_self,Finsupp.single_apply]
      by_cases h : i = j
      · subst h
        rw [if_pos rfl,if_pos rfl,smul_eq_mul,hε]
      · rw [if_neg h,if_neg (Ne.symm h),smul_zero]
    rw [h₂]
    exact hi.inverse_apply_self _
  rw [h₁,map_smul,smul_eq_mul,SlabCalculus.SlabMetric.hessian_apply,hc]
  congr 2
  have hr : SlabCalculus.region J χ = side J.carrier Space := by
    ext z
    exact ⟨fun h => ⟨h.1,mem_univ _⟩,fun h => ⟨h.1,mem_univ _⟩⟩
  have h₃ : SlabCalculus.first J χ v = fderivWithin ℝ v (side J.carrier Space) := by
    funext z
    rw [SlabCalculus.first,hr]
    rfl
  rw [SlabCalculus.second,h₃,hr,diff_space]
  have h₄ : DifferentiableWithinAt ℝ (fderivWithin ℝ v (side J.carrier Space))
      (side J.carrier Space) p :=
    ((hv.fderivWithin (Buffer.side_unique J) (m := ∞) (by simp)) p
      ⟨hp,mem_univ _⟩).differentiableWithinAt (by simp)
  have h₅ := fderivWithin_clm_apply (Buffer.side_unique J p ⟨hp,mem_univ _⟩) h₄
    (differentiableWithinAt_const (c := b i))
  have h₆ := DFunLike.congr_fun h₅ (b i)
  refine Eq.trans ?_ h₆.symm
  simp

/-- Fields which are smooth in the global chart are smooth fields of the slab. -/
theorem vector_of_contDiff {Y : ℝ × Space → ℝ × Space}
    (hY : ContDiffOn ℝ ∞ Y (side J.carrier Space)) : SmoothVector J Y := fun χ hχ => by
  have hs := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ)).contDiffOn fun z (hz : z ∈ region J χ) => hz.2.2
  have hd := (contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hχ)).fderiv_of_isOpen
    (m := ∞) χ.open_source (by simp)
  have h : ContDiffOn ℝ ∞ (coord χ Y) (region J χ) :=
    hY.comp (contDiff_fst.contDiffOn.prodMk hs) fun z hz => ⟨hz.1.1,mem_univ _⟩
  refine h.fst.prodMk ?_
  refine ((hd.comp hs fun z hz => χ.map_target hz.2.2).clm_apply h.snd).congr fun z _ => ?_
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (χ.symm z.2)) (Y (z.1,χ.symm z.2)).2 = _
  rw [mfderiv_eq_fderiv]
  rfl

theorem function_contDiff {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f) :
    ContDiffOn ℝ ∞ f (side J.carrier Space) :=
  (hf (chartAt Space 0) (chart_mem_maximalAtlas _)).mono
    fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩

theorem metric_contDiff (D : NormalSlab J Space Space) :
    ContDiffOn ℝ ∞ D.metric (side J.carrier Space) := by
  have hχ : chartAt Space (0:Space) ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas _
  have hz : ∀ z ∈ side J.carrier Space, z ∈ SlabCalculus.region J (chartAt Space (0:Space)) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  exact (((ofNormal D).inChart_smooth hχ).mono hz).congr fun z h =>
    ((SlabCalculus.formIn_normal D hχ (hz z h)).trans (congrFun (metricIn_space D 0) z)).symm

theorem lapse_contDiff (P : SpherePhase D) (θ : Sphere) :
    ContDiffOn ℝ ∞ (fun q => P.b q θ) (side J.carrier Space) := function_contDiff
  ((comp_b (P := P) (chart_mem_maximalAtlas θ) (preferred_angle (mem_univ θ))).regular
    (preferred_angle (mem_univ θ)))

variable (P : SpherePhase D) (θ : Sphere) {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `Hess u(X,Y) = -X(b⁻¹)g(L,Y) - b⁻¹g(𝐃_XL,Y)`. -/
theorem hessian_phase (X Y : ℝ × Space) : hessian D (P.phase θ) p X Y =
    -(diff J (fun q => (P.b q θ)⁻¹) p X * D.metric p (P.L p θ) Y +
      (P.b p θ)⁻¹ * D.metric p ((P.jet p θ).DL X) Y) := by
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have hb := lapse_contDiff P θ
  have hf : DifferentiableWithinAt ℝ (fun q => (P.b q θ)⁻¹) (side J.carrier Space) p :=
    ((hb.inv fun q hq => (P.b_pos hq.1 (mem_univ θ)).ne') p hq).differentiableWithinAt (by simp)
  have hL := vector_contDiff (P.smooth_L (mem_univ θ))
  have hm := metric_contDiff D
  have hg : DifferentiableWithinAt ℝ (fun q => D.metric q (P.L q θ) Y) (side J.carrier Space) p :=
    (((hm.clm_apply hL).clm_apply contDiffOn_const) p hq).differentiableWithinAt (by simp)
  have h₁ : diff J (fun q => diff J (P.phase θ) q Y) p X =
      fderivWithin ℝ (fun q => -((P.b q θ)⁻¹ * D.metric q (P.L q θ) Y))
        (side J.carrier Space) p X := by
    rw [diff_space]
    exact DFunLike.congr_fun (fderivWithin_congr
      (fun q (hq : q ∈ side J.carrier Space) => PhaseSlab.du_pair P hq.1 (mem_univ θ) Y)
        (PhaseSlab.du_pair P hp (mem_univ θ) Y)) X
  have h₂ := DFunLike.congr_fun (fderivWithin_fun_mul (side_unique J p hq) hf hg) X
  have h₃ := D.metric_rule (P.smooth_L (mem_univ θ))
    (vector_of_contDiff (contDiffOn_const (c := Y))) hp X
  rw [diff_space] at h₃
  rw [hessian,h₁,PhaseSlab.du_pair P hp (mem_univ θ),fderivWithin_fun_neg (side_unique J p hq),
    neg_apply,h₂,add_apply,smul_apply,smul_apply,h₃,diff_space]
  change _ = -(_ * _ + _ * D.metric p (D.cov p (fun q => P.L q θ) X) Y)
  simp only [smul_eq_mul]
  ring

/-- `□u = -b⁻¹τ`. -/
theorem box_phase : box D (P.phase θ) p = -amplitude P p θ := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hL := P.laws hp (mem_univ θ)
  set j := P.jet p θ with hj
  have h₁ : D.metric p (D.T p) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).1
  have h₂ : D.metric p (D.T p) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).1
  have n₁ : D.metric p (P.N p θ) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).2
  have n₂ : D.metric p (P.N p θ) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).2
  have hTT : D.metric p (D.T p) (D.T p) = -1 := hL.TT
  have hNN : D.metric p (P.N p θ) (P.N p θ) = 1 := hL.NN
  have hTN : D.metric p (D.T p) (P.N p θ) = 0 := hL.TN
  have hs (X Y : ℝ × Space) : D.metric p X Y = D.metric p Y X := hL.symm X Y
  have e₁₁ : D.metric p (b 1) (b 1) = 1 := hb.pair.pair 0 0
  have e₁₂ : D.metric p (b 1) (b 2) = 0 := hb.pair.pair 0 1
  have e₂₂ : D.metric p (b 2) (b 2) = 1 := hb.pair.pair 1 1
  have hB : ∀ i k, D.metric p (b i) (b k) =
      if i = k then (![-1,1,1,1] : Fin 4 → ℝ) i else 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [hb.time,hb.normal,hTT,hNN,hTN,h₁,h₂,n₁,n₂,e₁₁,e₁₂,e₂₂,hs _ (D.T p),
        hs _ (P.N p θ),hs (b 2) (b 1)]
  have hu : ContDiffOn ℝ ∞ (P.phase θ) (side J.carrier Space) :=
    function_contDiff (P.smooth_phase (mem_univ θ))
  rw [box_basis hu hp b (fun i => by fin_cases i <;> simp) hB,Fin.sum_univ_four]
  simp only [hessian_phase P θ hp,hb.time,hb.normal]
  have a₁ : D.metric p (P.L p θ) (D.T p) = -1 := by
    rw [PositivePhase.L,map_add,add_apply,hTT,hs,hTN,add_zero]
  have a₂ : D.metric p (P.L p θ) (P.N p θ) = 1 := by
    rw [PositivePhase.L,map_add,add_apply,hNN,hTN,zero_add]
  have a₃ : D.metric p (P.L p θ) (b 1) = 0 := by
    rw [PositivePhase.L,map_add,add_apply,h₁,n₁,add_zero]
  have a₄ : D.metric p (P.L p θ) (b 2) = 0 := by
    rw [PositivePhase.L,map_add,add_apply,h₂,n₂,add_zero]
  have c₁ : D.metric p (j.DL (D.T p)) (D.T p) = -j.qn := by
    have h := hL.time j.T j.N
    have h' : j.g (j.DT j.T) j.N = -j.k j.T j.N := by rw [Jet.k_apply,neg_neg]
    rw [hL.DT_T,hL.TN,hL.TT,h'] at h
    refine (hL.DL_T j.T).trans ?_
    change j.k j.T j.N = -j.dn j.N
    linarith
  have c₂ : D.metric p (j.DL (P.N p θ)) (P.N p θ) = -j.delta := by
    have h := hL.DL_L j.N
    rw [Jet.L,map_add,hL.DL_T j.N] at h
    change j.g (j.DL j.N) j.N = -j.k j.N j.N
    linarith
  have f₁ : j.proj (b 1) = b 1 := hb.fix_one hp
  have f₂ : j.proj (b 2) = b 2 := hb.fix_two hp
  have hf : PhaseSlab.ScreenFrame P p θ (axis b) :=
    ⟨fun a => PhaseSlab.mem_iff_proj P hp (mem_univ θ) |>.mpr
      (hb.pair.fix hp (mem_univ θ) a),fun a c => hb.pair.pair a c⟩
  have ht : PhaseSlab.tau P p θ = j.chi (b 1) (b 1) + j.chi (b 2) (b 2) := by
    rw [hf.tau hp (mem_univ θ),Fin.sum_univ_two]
    rfl
  have t₁ : j.chi (b 1) (b 1) = D.metric p (j.DL (b 1)) (b 1) := by
    rw [Jet.chi_apply,f₁]
    rfl
  have t₂ : j.chi (b 2) (b 2) = D.metric p (j.DL (b 2)) (b 2) := by
    rw [Jet.chi_apply,f₂]
    rfl
  have hb₀ : P.b p θ ≠ 0 := (P.b_pos hp (mem_univ θ)).ne'
  have hr : diff J (fun q => (P.b q θ)⁻¹) p (D.T p) + diff J (fun q => (P.b q θ)⁻¹) p (P.N p θ) =
      (P.b p θ)⁻¹ * (j.delta - j.qn) := by
    have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
    have h₀ := (((lapse_contDiff P θ) p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h₁ (X : ℝ × Space) : diff J (fun q => (P.b q θ)⁻¹) p X =
        -(P.b p θ ^ 2)⁻¹ * diff J (fun q => P.b q θ) p X :=
      DFunLike.congr_fun (((hasDerivAt_inv hb₀).comp_hasFDerivWithinAt p h₀).fderivWithin
        (side_unique J p hq)) X
    have h₂ := outgoing_lapse P θ hp
    rw [PositivePhase.L,map_add] at h₂
    rw [h₁,h₁,← mul_add,h₂]
    change -(P.b p θ ^ 2)⁻¹ * -(P.b p θ * (j.delta - j.qn)) = _
    field_simp
  rw [amplitude,ht,t₁,t₂,a₁,a₂,a₃,a₄,c₁,c₂]
  simp
  linear_combination (-1:ℝ) * hr

end Curvature.Optical.Buffer
