import Curvature.FIO.Face.Connection
import Curvature.FIO.Face.Regular
import Curvature.Optical.Buffer.Angular.OrdinaryPointwise
import Curvature.Optical.Buffer.Angular.SpatialRule
import Curvature.Optical.FixedFace.Broad.Observer
import Curvature.Optical.Negative.Evolution

/-!
# Cancellation in the normal nonaffinity derivative

Lemma `st:fd140-1:normal-d`. On the open slab the balance of `Bd + Lν₀` for the signed phase
`U = -u` already contains the cancellation of the lapse Hessian. All its terms are pairings of the
screen covectors `k₁,ζ,v`, which are continuous up to the caps, so the balance holds on the closed
slab. The formula for `Nd = ½(Ld - Bd)` follows from `|k(N,·)|² = δ² + |k₁|²` and
`g_t(ℓ,∇_NN) = ⟨k₁-ζ,v⟩`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Chart (Form Lin)
open Dispersive.Rays (joint_diff joint_B joint_L joint_d joint_nu joint_zeta)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (Adapted BufferSlab exists_adapted secondForm)
open Tensor (oneFormEquiv)
open scoped Curvature.NormalFoliation

section Definitions
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (p : ℝ × Space)

/-- The slice vector `ℓ = ∇log n`. -/
def accel : Space := B.slab.grad p fun q => Real.log (B.slab.n q)

/-- The orthogonal projection `ℓ_P` of `ℓ` onto the screen `P`. -/
def accelP : Space := (B.phase.proj p θ ((0:ℝ),accel B p)).2

/-- The screen metric dual `ζ^♯`. -/
def zetaSharp : Space := ((B.phase.jet p θ).sharp (B.phase.jet p θ).zeta).2

/-- The slice covector norm `|k(N,·)|`. -/
def normalK : ℝ := PhaseSlab.size B.slab p (one (secondForm B.slab p (B.phase.N p θ)))

end Definitions

section Pointwise
variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

theorem proj_fst (X : ℝ × Space) : (B.phase.proj p θ X).1 = 0 :=
  Adapted.fst_of hp ((B.phase.laws hp (mem_univ θ)).T_pair X)

theorem accel_pair (X : Space) :
    B.slab.slice p (accel B p) X = (B.phase.jet p θ).dn ((0:ℝ),X) :=
  (B.slab.grad_pair hp _ _).trans (PhaseSlab.diff_slice B.phase.smooth_logn hp B.slab _).symm

theorem accelP_eq : ((0:ℝ),accelP B θ p) = B.phase.proj p θ ((0:ℝ),accel B p) :=
  Prod.ext (proj_fst hp _).symm rfl

theorem zetaSharp_eq : ((0:ℝ),zetaSharp B θ p) =
    (B.phase.jet p θ).sharp (B.phase.jet p θ).zeta := by
  have hL := B.phase.laws hp (mem_univ θ)
  refine Prod.ext ?_ rfl
  rw [← hL.sharp_proj hL.zeta_proj]
  exact (proj_fst hp _).symm

/-- `ζ^♯` is the dual of `ζ` in the screen metric, and `ℓ_P` is the orthogonal projection of `ℓ`
onto the screen. -/
theorem dual_spec : ((0:ℝ),zetaSharp B θ p) ∈ PhaseSlab.screen B.phase p θ ∧
    ((0:ℝ),accelP B θ p) ∈ PhaseSlab.screen B.phase p θ ∧
    ∀ Y ∈ PhaseSlab.screen B.phase p θ,
      B.slab.slice p (zetaSharp B θ p) Y.2 = (B.phase.jet p θ).zeta Y ∧
      B.slab.slice p (accelP B θ p) Y.2 = B.slab.slice p (accel B p) Y.2 := by
  have hθ := mem_univ θ
  have hL := B.phase.laws hp hθ
  have hm (X : ℝ × Space) (hX : B.phase.proj p θ X = X) : X ∈ PhaseSlab.screen B.phase p θ := by
    rw [← hX]
    exact PhaseSlab.mem_screen_iff B.phase |>.mpr ⟨hL.pair_T X,hL.pair_N X⟩
  have hs (X : Space) (Y : ℝ × Space) (hY : Y ∈ PhaseSlab.screen B.phase p θ) :
      B.slab.slice p X Y.2 = B.slab.metric p ((0:ℝ),X) Y := by
    rw [PhaseSlab.metric_slice]
    simp only [mul_zero,zero_mul,zero_add]
  refine ⟨hm _ ?_,hm _ ?_,fun Y hY => ⟨?_,?_⟩⟩
  · rw [zetaSharp_eq hp]
    exact hL.sharp_proj hL.zeta_proj
  · rw [accelP_eq hp]
    exact hL.proj_proj _
  · rw [hs _ Y hY,zetaSharp_eq hp]
    exact hL.sharp_pair _ _
  · rw [hs _ Y hY,hs _ Y hY,accelP_eq hp]
    exact (hL.proj_symm _ _).trans
      (congrArg (B.slab.metric p ((0:ℝ),accel B p)) (PhaseSlab.proj_of_mem B.phase hY))

/-- The raised lapse differential on the screen is `ℓ_P`. -/
theorem sharp_v : (B.phase.jet p θ).sharp (B.phase.jet p θ).v = ((0:ℝ),accelP B θ p) := by
  have hL := B.phase.laws hp (mem_univ θ)
  rw [accelP_eq hp]
  refine hL.ext fun Z => ?_
  refine (hL.sharp_pair _ _).trans (Eq.symm ((hL.proj_symm _ _).trans ?_))
  have h : (B.phase.jet p θ).proj Z = ((0:ℝ),((B.phase.jet p θ).proj Z).2) :=
    Prod.ext (proj_fst hp Z) rfl
  rw [Jet.v_apply,h]
  refine Eq.trans ?_ (accel_pair (θ := θ) hp _)
  change B.slab.metric p _ _ = _
  rw [PhaseSlab.metric_slice]
  simp only [mul_zero,zero_add]

/-- `|k(N,·)|` is the length of the covector `k(N,·)` in the slice metric. -/
theorem normalK_basis {c : Basis (Fin 3) ℝ Space}
    (hc : Observer.OrthoFrame (B.slab.slice p).toBilinForm c) :
    0 ≤ normalK B θ p ∧ normalK B θ p ^ 2 =
      ∑ i, B.slab.k p (PhaseSlab.normal B.phase p θ) (c i) ^ 2 := by
  refine ⟨PhaseSlab.size_nonneg _ _,?_⟩
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame B.slab hp hc
  have ht : secondForm B.slab p (B.phase.N p θ) (b 0) = 0 := by
    rw [h₀]
    exact map_zero (B.slab.k p (B.phase.N p θ).2)
  rw [normalK,PhaseSlab.size_sq B.slab hp hb,
    ← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp,Fin.sum_univ_succ]
  have hz : ‖(one (secondForm B.slab p (B.phase.N p θ))) fun i =>
      b ((Equiv.funUnique (Fin 1) (Fin 4)).symm 0 i)‖ ^ 2 = 0 := by
    rw [sq_eq_zero_iff,norm_eq_zero]
    exact ht
  rw [hz,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  change secondForm B.slab p (B.phase.N p θ) (b i.succ) ^ 2 = _
  rw [hs i]
  rfl

/-- `|k(N,·)|² = k(N,N)² + |k₁|²`. -/
theorem normalK_sq : normalK B θ p ^ 2 = (B.phase.jet p θ).delta ^ 2 +
    (B.phase.jet p θ).kappa ((B.phase.jet p θ).sharp (B.phase.jet p θ).kappa) := by
  have hθ := mem_univ θ
  have hL := B.phase.laws hp hθ
  obtain ⟨b,hb⟩ := exists_adapted hp B.phase θ
  have hs : (B.phase.jet p θ).kappa ((B.phase.jet p θ).sharp (B.phase.jet p θ).kappa) =
      B.phase.size p θ (one (B.phase.jet p θ).kappa) ^ 2 := by
    have h := FixedFace.vsize_sharp hp hθ hL.kappa_proj
    rw [← h,PhaseSlab.vsize_sq B.slab hp]
    have h₁ : (B.phase.jet p θ).proj ((B.phase.jet p θ).sharp (B.phase.jet p θ).kappa) =
        (B.phase.jet p θ).sharp (B.phase.jet p θ).kappa := hL.sharp_proj hL.kappa_proj
    have h₂ : B.slab.metric p (B.slab.T p) (B.slab.sharp p (B.phase.jet p θ).kappa) = 0 := by
      have h₃ := hL.T_pair ((B.phase.jet p θ).sharp (B.phase.jet p θ).kappa)
      rw [h₁] at h₃
      exact h₃
    rw [PhaseSlab.observer_apply,h₂]
    refine (hL.sharp_pair _ _).symm.trans ?_
    simp only [mul_zero,add_zero]
    rfl
  have hk (X : ℝ × Space) (hX : B.phase.proj p θ X = X) :
      secondForm B.slab p (B.phase.N p θ) X = (B.phase.jet p θ).kappa X := by
    rw [Jet.kappa_apply]
    have h₁ : (B.phase.jet p θ).proj X = X := hX
    have h₂ : X = ((0:ℝ),X.2) := Prod.ext (by rw [← hX]; exact proj_fst hp X) rfl
    rw [h₁]
    conv_rhs => rw [h₂]
    exact (B.phase.jet_k _ _).symm
  have h₀ : secondForm B.slab p (B.phase.N p θ) (b 0) = 0 := by
    rw [hb.time]
    exact map_zero (B.slab.k p (B.phase.N p θ).2)
  have h₃ : secondForm B.slab p (B.phase.N p θ) (b 3) = (B.phase.jet p θ).delta := by
    rw [hb.normal]
    rfl
  rw [normalK,hb.one_sq hp,hs,hb.screen_one hp,Fin.sum_univ_four,h₀,h₃,
    hk _ (hb.fix_one hp),hk _ (hb.fix_two hp)]
  ring

/-- `∇_NN = (k₁-ζ)^♯`, tested with `ℓ`. -/
theorem accel_turn : B.slab.slice p (accel B p)
    (PhaseSlab.nabla B.slab hp (fun x => PhaseSlab.normal B.phase (p.1,x) θ) p.2
      (PhaseSlab.normal B.phase p θ)) = (B.phase.jet p θ).kappa ((0:ℝ),accelP B θ p) -
        (B.phase.jet p θ).zeta ((0:ℝ),accelP B θ p) := by
  have hθ := mem_univ θ
  have hL := B.phase.laws hp hθ
  set j := B.phase.jet p θ with hj
  set V := (j.DL - j.DT) j.N with hV
  set Y : ℝ × Space := ((0:ℝ),accelP B θ p) with hY
  have hYp : j.proj Y = Y := by
    rw [hY,accelP_eq hp]
    exact hL.proj_proj _
  have hc : B.slab.cov p (fun q => ((0:ℝ),PhaseSlab.normal B.phase q θ))
      ((0:ℝ),PhaseSlab.normal B.phase p θ) = V := by
    rw [hV,hj,← Buffer.cov_normal B.phase θ hp]
    rfl
  have h₁ : ((0:ℝ),PhaseSlab.nabla B.slab hp (fun x => PhaseSlab.normal B.phase (p.1,x) θ) p.2
      (PhaseSlab.normal B.phase p θ)) = V + B.slab.metric p V (B.slab.T p) • B.slab.T p := by
    refine (congrArg (fun v : Space => ((0:ℝ),v)) (PhaseSlab.covE_slice B.slab hp
      (Y := fun q => PhaseSlab.normal B.phase q θ) (Buffer.smooth_N B.phase θ) _).symm).trans ?_
    exact (PhaseSlab.covE_projection B.slab hp _ _).trans (by rw [hc])
  have hVN : j.g V j.N = 0 := by
    have h₁ : j.g (j.DL j.N) j.L = 0 := hL.DL_L _
    have h₂ : j.g (j.DL j.N) j.T = j.k j.N j.N := hL.DL_T _
    rw [Jet.L,map_add,h₂,Jet.k_apply] at h₁
    rw [hV,sub_apply,map_sub,sub_apply]
    linarith
  have hVY : j.g V Y = j.kappa Y - j.zeta Y := by
    have h₂ := hL.L_pair Y
    rw [hYp] at h₂
    have h₃ : j.g (j.DL j.N) Y = -j.zeta Y := by
      rw [hL.along_N,map_sub,map_smul,sub_apply,smul_apply,h₂,smul_zero,zero_sub,hL.sharp_pair]
    have h₄ : j.kappa Y = -j.g (j.DT j.N) Y := by rw [Jet.kappa_apply,hYp,Jet.k_apply]
    rw [hV,sub_apply,map_sub,sub_apply,h₃,h₄]
    ring
  have hT : j.g ((0:ℝ),accel B p) j.T = 0 := by
    change B.slab.metric p _ (B.slab.T p) = 0
    rw [show B.slab.metric p ((0:ℝ),accel B p) (B.slab.T p) =
      B.slab.metric p (B.slab.T p) ((0:ℝ),accel B p) from hL.symm _ _,PhaseSlab.T_pair B.slab hp]
    simp
  have hs := Jet.Laws.split (j := j) ((0:ℝ),accel B p)
  rw [hT,zero_smul,sub_zero] at hs
  have h₅ : B.slab.slice p (accel B p) (PhaseSlab.nabla B.slab hp
      (fun x => PhaseSlab.normal B.phase (p.1,x) θ) p.2 (PhaseSlab.normal B.phase p θ)) =
      j.g ((0:ℝ),accel B p) (V + B.slab.metric p V (B.slab.T p) • B.slab.T p) := by
    rw [← h₁]
    change _ = B.slab.metric p _ _
    rw [PhaseSlab.metric_slice]
    simp only [mul_zero,zero_add]
  rw [h₅,map_add,map_smul]
  rw [show j.g ((0:ℝ),accel B p) (B.slab.T p) = 0 from hT,smul_zero,add_zero,hs,map_add,map_smul,
    add_apply,smul_apply,hL.symm j.N V,hVN,smul_zero,add_zero,← hVY,hL.symm V Y]
  exact congrArg (fun X => j.g X V) (accelP_eq hp).symm

end Pointwise

/-! ### The balance on the open slab -/

section Interior
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)
  (q : times (Time.Domain.closedInterval B.pos) × Space)

/-- The raised covectors of the signed datum are those of the slab. -/
private theorem open_sharp {F : Tensor.Field (ℝ × Space)
    (times (Time.Domain.closedInterval B.pos) × Space) 0 1} {a : Lin (ℝ × Space) ℝ}
    (hF : ∀ X, oneFormEquiv _ (F q) X = a X)
    (ha : ∀ X, a (B.phase.proj (slabPoint q) θ X) = a X) :
    (signedDatum B θ).screen.sharp F q = (B.phase.jet (slabPoint q) θ).sharp a := by
  have hp : (slabPoint q).1 ∈ Icc 0 S := interior_subset (slabPoint_interior q)
  have hL := B.phase.laws hp (mem_univ θ)
  have hproj (X : ℝ × Space) : ((signedDatum B θ).screen.fibre q).proj X =
      B.phase.proj (slabPoint q) θ X := PhaseSlab.signed_proj B.phase (mem_univ θ) B.vacuum
        B.maximal q X
  have hm := (signedDatum B θ).screen.sharp_mem (mem_univ q) F
  have h₁ : B.phase.proj (slabPoint q) θ ((signedDatum B θ).screen.sharp F q) =
      (signedDatum B θ).screen.sharp F q := (hproj _).symm.trans (Screen.proj_eq _ hm)
  refine hL.ext fun Z => ?_
  rw [hL.sharp_pair]
  have h₂ := (signedDatum B θ).screen.sharp_pair F
    ⟨_,((signedDatum B θ).screen.validAt (mem_univ q)).proj_mem Z⟩
  have h₃ : (B.phase.jet (slabPoint q) θ).g ((signedDatum B θ).screen.sharp F q)
      (B.phase.proj (slabPoint q) θ Z) = a (B.phase.proj (slabPoint q) θ Z) := by
    rw [← hF,← hproj]
    exact h₂
  rw [ha] at h₃
  rw [← h₃]
  conv_lhs => rw [← h₁]
  exact hL.proj_symm _ _

private theorem open_pair {F G : Tensor.Field (ℝ × Space)
    (times (Time.Domain.closedInterval B.pos) × Space) 0 1} {a c : Lin (ℝ × Space) ℝ}
    (hF : ∀ X, oneFormEquiv _ (F q) X = a X) (hG : ∀ X, oneFormEquiv _ (G q) X = c X)
    (hc : ∀ X, c (B.phase.proj (slabPoint q) θ X) = c X) :
    (signedDatum B θ).screen.pair F G q = a ((B.phase.jet (slabPoint q) θ).sharp c) := by
  rw [(signedDatum B θ).screen.pair_sharp (mem_univ q),open_sharp B θ q hG hc]
  exact hF _

end Interior

/-- The balance of `Bd + Lν₀` in the fields of the slab. -/
def balance {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (p : ℝ × Space) : ℝ :=
  let j := B.phase.jet p θ
  2 * B.phase.rho p θ + (2 * j.kappa (j.sharp j.kappa) + 4 * j.kappa (j.sharp j.zeta) -
    2 * (j.kappa (j.sharp j.v) + j.zeta (j.sharp j.v))) + 2 * j.d * j.nu

section Closed
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

local notation "Jt" => Time.Domain.closedInterval B.pos

private theorem open_balance (q : times Jt × Space) :
    diff Jt (fun p => (B.phase.jet p θ).d) (slabPoint q) (B.phase.B (slabPoint q) θ) +
      diff Jt (fun p => (B.phase.jet p θ).nu) (slabPoint q) (B.phase.L (slabPoint q) θ) =
        balance B θ (slabPoint q) := by
  have hθ := mem_univ θ
  have hp : (slabPoint q).1 ∈ Icc 0 S := interior_subset (slabPoint_interior q)
  have hL := B.phase.laws hp hθ
  have h := (signedDatum B θ).lapse_balance (mem_univ q)
  have hd : (signedDatum B θ).d = fun q => (B.phase.jet (slabPoint q) θ).d :=
    funext fun q => PhaseSlab.signed_d B.phase hθ B.vacuum B.maximal q
  have hν : (signedDatum B θ).nu = fun q => (B.phase.jet (slabPoint q) θ).nu :=
    funext fun q => PhaseSlab.signed_nu B.phase hθ B.vacuum B.maximal q
  have h₁ : act (signedDatum B θ).B (signedDatum B θ).d q =
      diff Jt (fun p => (B.phase.jet p θ).d) (slabPoint q) (B.phase.B (slabPoint q) θ) := by
    rw [act,hd,show (signedDatum B θ).B q = B.phase.B (slabPoint q) θ from
      PhaseSlab.signed_B B.phase hθ B.vacuum B.maximal q]
    exact open_diff (PhaseSlab.joint_slab (joint_d (P := B.phase)) hθ) q _
  have h₂ : act (signedDatum B θ).L (signedDatum B θ).nu q =
      diff Jt (fun p => (B.phase.jet p θ).nu) (slabPoint q) (B.phase.L (slabPoint q) θ) := by
    rw [act,hν,show (signedDatum B θ).L q = B.phase.L (slabPoint q) θ from
      PhaseSlab.signed_L B.phase hθ B.vacuum B.maximal q]
    exact open_diff (PhaseSlab.joint_slab (joint_nu (P := B.phase)) hθ) q _
  have hκ := PhaseSlab.signed_kappa B.phase hθ B.vacuum B.maximal q
  have hζ := PhaseSlab.signed_zeta B.phase hθ B.vacuum B.maximal q
  have hv := PhaseSlab.signed_v B.phase hθ B.vacuum B.maximal q
  have h₃ : (signedDatum B θ).rho q = B.phase.rho (slabPoint q) θ := signed_rho B θ q
  have p₁ : (signedDatum B θ).screen.normSq (signedDatum B θ).kappa q = _ :=
    open_pair B θ q hκ hκ hL.kappa_proj
  have p₂ := open_pair B θ q hκ hζ hL.zeta_proj
  have p₃ := open_pair B θ q hκ hv hL.v_proj
  have p₄ := open_pair B θ q hζ hv hL.v_proj
  have p₅ : (signedDatum B θ).d q = (B.phase.jet (slabPoint q) θ).d := congrFun hd q
  have p₆ : (signedDatum B θ).nu q = (B.phase.jet (slabPoint q) θ).nu := congrFun hν q
  rw [h₁,h₂,h₃,p₅,p₆,Negative.quadratic,ScreenField.pair_add_left] at h
  rw [show (signedDatum B θ).screen.normSq (signedDatum B θ).kappa q = _ from p₁,
    show (signedDatum B θ).screen.pair (signedDatum B θ).kappa (signedDatum B θ).zeta q = _ from p₂,
    show (signedDatum B θ).screen.pair (signedDatum B θ).kappa (signedDatum B θ).v q = _ from p₃,
    show (signedDatum B θ).screen.pair (signedDatum B θ).zeta (signedDatum B θ).v q = _ from p₄]
    at h
  rw [balance]
  linarith

/-- The balance on the closed slab. -/
theorem closed_balance {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    diff Jt (fun p => (B.phase.jet p θ).d) p (B.phase.B p θ) +
      diff Jt (fun p => (B.phase.jet p θ).nu) p (B.phase.L p θ) = balance B θ p := by
  have hκ := joint_tensorSmooth B θ (joint_kappa B)
  have hv := joint_tensorSmooth B θ (joint_v B)
  have hζ := joint_tensorSmooth B θ (joint_zeta (P := B.phase))
  have hd := (joint_contDiffOn B θ (joint_d (P := B.phase))).continuousOn
  have hν := (joint_contDiffOn B θ (joint_nu (P := B.phase))).continuousOn
  have hρ := (joint_contDiffOn B θ (PositivePhase.joint_rho (P := B.phase))).continuousOn
  have h₁ := (joint_contDiffOn B θ (joint_diff (joint_d (P := B.phase)) joint_B)).continuousOn
  have h₂ := (joint_contDiffOn B θ (joint_diff (joint_nu (P := B.phase)) joint_L)).continuousOn
  refine eq_on_caps B.pos (h₁.add h₂) ?_ (fun p hp => ?_) hp
  · exact ((continuousOn_const.mul hρ).add (((continuousOn_const.mul
      (sharp_continuousOn B θ hκ hκ)).add (continuousOn_const.mul
        (sharp_continuousOn B θ hκ hζ))).sub (continuousOn_const.mul
          ((sharp_continuousOn B θ hκ hv).add (sharp_continuousOn B θ hζ hv))))).add
            ((continuousOn_const.mul hd).mul hν)
  · have hi : p.1 ∈ interior (Jt).carrier := by
      change p.1 ∈ interior (Icc 0 S)
      rwa [interior_Icc]
    exact open_balance B θ (⟨p.1,hi⟩,p.2)

/-- **Lemma** `st:fd140-1:normal-d`. The cancellation in the normal derivative of the
nonaffinity, on the closed slab. -/
theorem normal_d {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.N p θ) =
      1/2 * (diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.L p θ) +
          diff Jt (fun q => (B.phase.jet q θ).nu) p (B.phase.L p θ)) - B.phase.rho p θ +
        (B.phase.jet p θ).qn ^ 2 - normalK B θ p ^ 2 -
        2 * B.slab.k p (zetaSharp B θ p - accelP B θ p) (PhaseSlab.normal B.phase p θ) -
        B.slab.slice p (accel B p) (PhaseSlab.nabla B.slab hp
          (fun x => PhaseSlab.normal B.phase (p.1,x) θ) p.2 (PhaseSlab.normal B.phase p θ)) := by
  have hθ := mem_univ θ
  have hL := B.phase.laws hp hθ
  have h := closed_balance B θ hp
  have hN : B.phase.N p θ = (1/2:ℝ) • (B.phase.L p θ - B.phase.B p θ) := by
    change B.phase.N p θ = (1/2:ℝ) • ((B.slab.T p + B.phase.N p θ) - (B.slab.T p - B.phase.N p θ))
    module
  have hk (X : Space) (hX : (B.phase.jet p θ).proj ((0:ℝ),X) = ((0:ℝ),X)) :
      B.slab.k p X (PhaseSlab.normal B.phase p θ) = (B.phase.jet p θ).kappa ((0:ℝ),X) := by
    have h₁ := hL.k_N ((0:ℝ),X)
    rw [hX] at h₁
    exact h₁
  have hz : (B.phase.jet p θ).proj ((0:ℝ),zetaSharp B θ p) = ((0:ℝ),zetaSharp B θ p) := by
    rw [zetaSharp_eq hp]
    exact hL.sharp_proj hL.zeta_proj
  have ha : (B.phase.jet p θ).proj ((0:ℝ),accelP B θ p) = ((0:ℝ),accelP B θ p) := by
    rw [accelP_eq hp]
    exact hL.proj_proj _
  rw [hN,map_smul,map_sub,smul_eq_mul,normalK_sq hp,accel_turn hp,map_sub,_root_.sub_apply,
    hk _ hz,hk _ ha,zetaSharp_eq hp,← sharp_v hp]
  rw [balance] at h
  simp only [Jet.d,Jet.nu] at h ⊢
  linarith

end Closed
end Curvature.FIO.Face
