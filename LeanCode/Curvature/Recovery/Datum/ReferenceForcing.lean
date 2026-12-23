import Curvature.Optical.FixedFace.Projections.Norm
import Curvature.Optical.Lapse.Leaf.Lengths
import Curvature.Recovery.Datum.InverseSource

/-!
# Top differentiated forcing on a reference interval

Proposition `st:a25-reference-forcing:estimate`. By the generating identity the gradient of
`F_J = □ d_J B` is the sum of `d d_J G` and of the marked sources `d d_{J₁} [□,d_i] d_{J₂} B`. The
lemmas on the sources and on the inverse source bound both parts by `C η Y_m`, and `Y_m` is at most
twice the sum of the five budgets.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open LapseWords (dW)

variable {κ : ForcingConstants} {m : ℕ}

section Single

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

theorem smooth_markedWave (W : List (Fin 3)) (k : Fin W.length) :
    SmoothArray x.I (x.markedWave W k) := fun a => by
  have hu := dW_smooth x.C (W.drop (k + 1)) (x.smooth_B' a)
  exact dW_smooth x.C (W.take k) ((box_smooth x.C (hu.directional (x.C.smooth _))).sub
    ((box_smooth x.C hu).directional (x.C.smooth _)))

/-- The array `d_W G` -/
def inverseWord (W : List (Fin 3)) (p : x.M) (a : Fin 3 × Fin 4 × Fin 4) : ℝ :=
  dW x.C W (fun q => x.G q a) p

theorem smooth_inverseWord (W : List (Fin 3)) : SmoothArray x.I (x.inverseWord W) :=
  fun a => dW_smooth x.C W (x.smooth_G a)

/-- `dF_W = d d_W G + ∑ d d_{W₁} [□,d_i] d_{W₂} B` -/
theorem forcing_gradient (W : List (Fin 3)) (p : x.M) (a : Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    grad x.C (waveWord x.C x.B' W) p a = grad x.C (x.inverseWord W) p a +
      ∑ k : Fin W.length, grad x.C (x.markedWave W k) p a := by
  have h₁ : (fun q => waveWord x.C x.B' W q a.2) = fun q => x.inverseWord W q a.2 +
      ∑ k : Fin W.length, x.markedWave W k q a.2 :=
    funext fun q => Generating.wave_word x.C x.smooth_B' W q a.2
  have h₂ := dW_add x.C [a.1] (x.smooth_inverseWord W a.2)
    (.sum Finset.univ fun k => x.smooth_markedWave W k a.2) p
  have h₃ := dW_sum x.C [a.1] Finset.univ (fun k => x.smooth_markedWave W k a.2) p
  exact ((congrArg (fun f => x.C.d f p a.1) h₁).trans h₂).trans (congrArg _ h₃)

theorem gradient_word (w : Fin m → Fin 3) (p : x.M) :
    arrayNorm (grad x.C (x.inverseWord (List.ofFn w)) p) ≤ arrayNorm (jet x.C (m + 1) x.G p) := by
  have h : grad x.C (x.inverseWord (List.ofFn w)) p =
      grad x.C (jet x.C m x.G) p ∘ fun a => (a.1,(w,a.2)) := by
    funext a
    exact congrArg (fun f => x.C.d f p a.1) (funext fun q => (jet_apply x.C m q w a.2).symm)
  rw [h]
  refine (Optical.Lapse.arrayNorm_injective (fun a b h => ?_) _).trans_eq
    ((grad_jet x.C m p).trans (by rw [Nat.add_comm]))
  exact Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2

/-- The norm of the differentiated forcing for one word -/
theorem forcing_word (w : Fin m → Fin 3) : x.leaves.bulk (grad x.C (waveWord x.C x.B'
    (List.ofFn w))) ≤ x.P.slab.sizeG x.K x.B m + ∑ k : Fin (List.ofFn w).length,
      x.leaves.bulk (grad x.C (x.markedWave (List.ofFn w) k)) := by
  have hG : Measurable fun p => arrayNorm (jet x.C (m + 1) x.G p) :=
    measurable_length (x.smooth_G.jet (m + 1)).measurable
  have hM (k : Fin (List.ofFn w).length) :
      Measurable fun p => arrayNorm (grad x.C (x.markedWave (List.ofFn w) k) p) :=
    measurable_length (x.smooth_markedWave _ k).grad.measurable
  have h₀ {ι : Type} [Fintype ι] (U : x.M → ι → ℝ) :
      x.leaves.bulk (single fun y => arrayNorm (U y)) ≤ x.leaves.bulk U := x.bulk_mono fun y =>
    (single_length _ y).trans_le (abs_of_nonneg (arrayNorm_nonneg _)).le
  have hs : Measurable fun p => ∑ k, arrayNorm (grad x.C (x.markedWave (List.ofFn w) k) p) :=
    Finset.measurable_sum _ fun k _ => hM k
  refine (x.bulk_majorant (hG.add hs) zero_le_one fun p => ?_).trans ?_
  · rw [one_mul,funext fun a => x.forcing_gradient (List.ofFn w) p a]
    exact (DivCurl.arrayNorm_add _ _).trans (add_le_add (x.gradient_word w p)
      (Optical.FixedFace.Projection.arrayNorm_sum _))
  · rw [ENNReal.ofReal_one,one_mul]
    exact (x.bulk_add hG hs).trans (add_le_add (h₀ _) ((x.bulk_finset _ hM).trans
      (Finset.sum_le_sum fun k _ => h₀ _)))

/-- `Y_m ≤ 2 (𝓔_m + N_m + V_m + P_m + D_m)` -/
theorem Y_le_budget : x.Y ≤ 2 * (x.energy m + x.N m + x.V m + x.signed m + x.D m) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' x.datum.order
  have hX : x.X' m = x.N m + x.D m + x.V m := by
    subst hr
    rfl
  have hY : x.Y = x.N m + x.D m + x.V m + (x.energy m + (x.N m + x.D m)) + x.signed m := by
    rw [← hX]
    rfl
  calc x.Y = (x.energy m + x.N m + x.V m + x.signed m + x.D m) + (x.N m + x.D m) := by
        rw [hY]
        ring
    _ ≤ (x.energy m + x.N m + x.V m + x.signed m + x.D m) +
        (x.energy m + x.N m + x.V m + x.signed m + x.D m) := by
        refine add_le_add le_rfl (add_le_add ?_ le_rfl)
        exact ((le_add_self.trans le_self_add).trans le_self_add)
    _ = _ := (two_mul _).symm

theorem budget_finite : x.energy m + x.N m + x.V m + x.signed m + x.D m < ⊤ := by
  obtain ⟨hD,hN,hE,hV,hP⟩ := x.datum.finite
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hE,hN⟩,hV⟩,hP⟩,hD⟩

end Single

/-- The estimate for the parameters `κ` -/
theorem forcing_estimate (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.forcing m + x.P.slab.sizeG x.K x.B m ≤
      ENNReal.ofReal c * (ENNReal.ofReal x.η *
        (x.energy m + x.N m + x.V m + x.signed m + x.D m)) := by
  obtain ⟨c₁,h₁,hG⟩ := inverse_source_norm.{u₁,u₂,u₃} κ m
  obtain ⟨c₂,h₂,hS⟩ := differentiated_sources.{u₁,u₂,u₃} κ m
  have hc₁ : 0 ≤ c₁ := zero_le_one.trans h₁
  have hc₂ : 0 ≤ c₂ := zero_le_one.trans h₂
  let n : ℕ := Fintype.card (Fin m → Fin 3) + 1
  refine ⟨(n * c₁ + c₂) * 2,?_,fun x => ?_⟩
  · have : 0 ≤ (n:ℝ) * c₁ := by positivity
    linarith
  have h₃ : x.forcing m ≤ Fintype.card (Fin m → Fin 3) * x.P.slab.sizeG x.K x.B m +
      ∑ w : Fin m → Fin 3, ∑ k : Fin (List.ofFn w).length,
        x.leaves.bulk (grad x.C (x.markedWave (List.ofFn w) k)) := by
    refine (Finset.sum_le_sum fun w _ => x.forcing_word w).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc x.forcing m + x.P.slab.sizeG x.K x.B m
      ≤ n * x.P.slab.sizeG x.K x.B m + ∑ w : Fin m → Fin 3, ∑ k : Fin (List.ofFn w).length,
          x.leaves.bulk (grad x.C (x.markedWave (List.ofFn w) k)) := by
        refine (add_le_add h₃ le_rfl).trans_eq ?_
        push_cast [n]
        ring
    _ ≤ n * (ENNReal.ofReal c₁ * (x.eta * x.Y)) + ENNReal.ofReal c₂ * (x.eta * x.Y) :=
        add_le_add (mul_le_mul_right (hG x) _) (le_add_self.trans (hS x))
    _ = ENNReal.ofReal (n * c₁ + c₂) * (x.eta * x.Y) := by
        rw [ENNReal.ofReal_add (by positivity) hc₂,ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal (n * c₁ + c₂) * (x.eta *
        (2 * (x.energy m + x.N m + x.V m + x.signed m + x.D m))) :=
        mul_le_mul_right (mul_le_mul_right x.Y_le_budget _) _
    _ = _ := by
        rw [ENNReal.ofReal_mul (q := 2) (by positivity),ENNReal.ofReal_ofNat]
        ring

/-- **Proposition** `st:a25-reference-forcing:estimate`. The constant depends only on `m`, on
`Λ, K, L, L_sp` and on the numbers `L_j` with `1 ≤ j < m`. For every datum of the order `m ≥ 1` the
quantities are finite, and `J_m + ‖d^(m+1) G‖ ≤ C_m η (𝓔_m + N_m + V_m + P_m + D_m)`. -/
theorem reference_forcing (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ κ' : ForcingConstants, κ'.metric = κ.metric → κ'.phase = κ.phase → κ'.low = κ.low →
      κ'.spatial = κ.spatial → (∀ j, 1 ≤ j → j < m → κ'.step j = κ.step j) →
        ∀ x : ForcingModel.{u₁,u₂,u₃} κ' m,
          x.energy m + x.N m + x.V m + x.signed m + x.D m < ⊤ ∧
          x.forcing m + x.P.slab.sizeG x.K x.B m < ⊤ ∧
          x.forcing m + x.P.slab.sizeG x.K x.B m ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η *
            (x.energy m + x.N m + x.V m + x.signed m + x.D m)) := by
  obtain ⟨c,h₁,hc⟩ := forcing_estimate.{u₁,u₂,u₃} κ m
  refine ⟨c,h₁,fun κ' e₁ e₂ e₃ e₄ e₅ x => ?_⟩
  have key : x.forcing m + x.P.slab.sizeG x.K x.B m ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η *
      (x.energy m + x.N m + x.V m + x.signed m + x.D m)) := by
    obtain ⟨a,b,l,s,q,_,_,_⟩ := κ
    obtain ⟨a',b',l',s',q',_,_,_⟩ := κ'
    subst e₁ e₂ e₃ e₄
    exact hc { x with datum := x.datum.congr_step (by assumption) fun j h₁ h₂ => (e₅ j h₁ h₂).symm }
  exact ⟨x.budget_finite,key.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.budget_finite)),key⟩

end Curvature.Recovery.ForcingModel
