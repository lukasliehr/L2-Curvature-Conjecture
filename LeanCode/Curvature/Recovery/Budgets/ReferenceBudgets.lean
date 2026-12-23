import Curvature.Recovery.Budgets.LoweredFamilies
import Curvature.Recovery.Budgets.OrderBounds
import Curvature.Recovery.Budgets.SecondForm
import Curvature.Recovery.Remainder.Partition

/-!
# Uniform intrinsic budgets on the retained reference pair

Theorem `st:a20-reference-budgets:main`. For the parameters of `st:fd179-1:prefix` there are numbers
`0 < η₀ ≤ 1`, `C ≥ 1` and `C_m ≥ 1` with the stated estimates for every datum of size `η ≤ η₀`,
where `η = Mε`. The estimates of the order `m` hold on every closed cut `[a,b]` of positive length
with the size `D_m(a)` of its left end on the right side. They follow by induction on `m` from
`st:fd179-1:partition`, applied to the interval datum given by all word atoms. The constant `C_m` is
fixed after `C_1,…,C_(m-1)`, before any datum.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open AtomData (EntryIndex place windowOf)
open LowReference (LowEstimates scalarSource time_time whole)
open ProductSlab (EntryWave leftOf)
open ProductSlab.FixedPhase (capLabels)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {κ : PrefixConstants} {S : ℝ} {D : PrefixDatum.{u} κ S}

/-- The conclusions of `st:a20-reference-budgets:main` for one choice of the paths, the sources and
the versions of the corrected sources. The size is `η = Mε`, and `sizeD K η m` is the geometric size
`D_m(a)` at the left end of the cut `K = [a,b]`. -/
structure IntrinsicBudgets (R : EntryFamilies D) (C : ℝ) (Cm : ℕ → ℝ) : Prop where
  /-- All conclusions of `st:a25-short-atoms:wave` for every entry of `d^j B` on every cut. -/
  waves : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j),
    EntryWave D.short.data (AtomData.entry D.jet.euclidean D.entries (List.ofFn a.1) a.2 ∘
      place D.framed D.wave.full) (R.y j a) (R.F j a) (windowOf K hK) ((R.versions j).G K hK a)
  /-- The families have two point tags at the left cap and two copies of the cut, and the
  coefficients of the short waves. -/
  families : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right) (a : EntryIndex j),
    (R.data K hK j a).labels = capLabels (windowOf K hK) ∧
    HEq (R.data K hK j a).f (D.short.data.signed (windowOf K hK)
      (leftOf (windowOf K hK) (R.y j a)) ((R.versions j).G K hK a))
  /-- `P_j(I)` is the sum of the budgets of these families. -/
  budgets : ∀ (j : ℕ) (K : ClosedCut D.framed.J) (hK : K.left < K.right),
    FramedSlab.sizeP (some (R.data K hK j)) = ∑ a : EntryIndex j,
      ENNReal.ofReal (D.short.data.signedBudget (windowOf K hK)
        (leftOf (windowOf K hK) (R.y j a)) ((R.versions j).G K hK a))
  /-- `N_0 + 𝓔_0 + S_0 + P_0 + sup D_0(s) ≤ C η` -/
  zero_fields : ∀ (K : ClosedCut D.framed.J) (hK : K.left < K.right),
    D.framed.slab.sizeN K D.entries 0 + D.framed.slab.sizeE D.framed.long D.faces K D.entries 0 +
      D.framed.slab.sizeS K D.entries 0 + FramedSlab.sizeP (some (R.data K hK 0)) +
      ⨆ s : K.interval, D.framed.slab.geometricSize (κ.M * D.ε) 0
        (K.interval.inclusion K.subset s) ≤ ENNReal.ofReal (C * (κ.M * D.ε))
  /-- `K_0 + J_0 + ‖G‖_{L²L⁶(I)} ≤ C η²` with `G = □B` -/
  zero_sources : ∀ K : ClosedCut D.framed.J,
    D.framed.slab.sizeK K D.entries + D.framed.slab.sizeJ K D.entries 0 +
      (D.framed.slab.over K).mixed 2 6 (waveField D.jet.euclidean (matrices D.entries.B)) ≤
        ENNReal.ofReal (C * (κ.M * D.ε) ^ 2)
  /-- `T²B = H_sc - G` with `H_sc = ΔB + Σ (e_i log n) e_i B` -/
  second_rate : ∀ p a, time D.jet.euclidean (time D.jet.euclidean (matrices D.entries.B)) p a =
    scalarSource D.jet.euclidean D.entries p a -
      waveField D.jet.euclidean (matrices D.entries.B) p a
  /-- `‖H_sc‖_{L^∞L²(I)} ≤ C η` -/
  scalar : ∀ K : ClosedCut D.framed.J,
    (D.framed.slab.over K).sup 2 (scalarSource D.jet.euclidean D.entries) ≤
      ENNReal.ofReal (C * (κ.M * D.ε))
  /-- `‖dG‖_{L²(dV;I)} ≤ C η²` -/
  gradient : ∀ K : ClosedCut D.framed.J, (D.framed.slab.over K).bulk (grad D.jet.euclidean
    (waveField D.jet.euclidean (matrices D.entries.B))) ≤ ENNReal.ofReal (C * (κ.M * D.ε) ^ 2)
  /-- The two estimates of every order `m ≥ 1`. The second one also contains the additional sum. -/
  orders : ∀ m, 1 ≤ m → ∀ (K : ClosedCut D.framed.J) (hK : K.left < K.right),
    OrderEstimates D.framed R.data (κ.M * D.ε) (Cm m) m K hK
  /-- `M_m ≤ C_m η D_m(a)` -/
  mixed : ∀ m, 1 ≤ m → ∀ K : ClosedCut D.framed.J, K.left < K.right →
    D.framed.slab.sizeM K D.entries (κ.M * D.ε) m ≤
      ENNReal.ofReal (Cm m * (κ.M * D.ε)) * D.framed.slab.sizeD K (κ.M * D.ε) m
  /-- `sup P_m(Σ_s) ≤ C_m D_m(0)` with the intrinsic size of `st:zp-s001:initial-size` -/
  leaves : ∀ m, 1 ≤ m → ⨆ s : D.framed.J, (D.jet.euclidean.spatial
      (D.framed.slab.level s)).intrinsicSize (D.framed.slab.leafForm_regular s) m ≤
    ENNReal.ofReal (Cm m) * D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) m
  /-- `sup (‖𝐑‖₂ + ‖k‖_∞) ≤ C_1 D_1(0)` -/
  curvature : ⨆ s : D.framed.J, (D.framed.slab.leaves.slice 2 (curvatureField D.jet.euclidean) s +
      D.framed.slab.leaves.slice ⊤ (secondField D.jet.euclidean) s) ≤
    ENNReal.ofReal (Cm 1) * D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) 1
  /-- `P_1([0,S]) ≤ C D_1(0)` -/
  first : FramedSlab.sizeP (some (R.data (whole D.framed) D.framed.lt 1)) ≤
    ENNReal.ofReal C * D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) 1

/-- **Theorem** `st:a20-reference-budgets:main`. The numbers `η₀`, `C` and `C_m` depend only on the
parameters of `st:fd179-1:prefix`. For every datum of size `η = Mε ≤ η₀` the low estimates hold with
the constant C, all sizes `D_m(s)` are finite and there are paths, sources and versions. For every
choice of them all conclusions hold, and the families may be taken for the lowered entries with the
row signs on all data. -/
theorem reference_budgets (κ : PrefixConstants) : ∃ η₀ ∈ Ioc (0:ℝ) 1, ∃ C : ℝ, 1 ≤ C ∧
    ∃ Cm : ℕ → ℝ, (∀ m, 1 ≤ m → 1 ≤ Cm m) ∧
      ∀ {S : ℝ} (D : PrefixDatum.{u} κ S), κ.M * D.ε ≤ η₀ →
        LowEstimates D.framed D.entries D.faces C (κ.M * D.ε) ∧
        (∀ (m : ℕ) (s : D.framed.J), D.framed.slab.geometricSize (κ.M * D.ε) m s < ⊤) ∧
        Nonempty (EntryFamilies D) ∧
        ∀ R : EntryFamilies D, IntrinsicBudgets R C Cm ∧ LoweredFamilies R := by
  obtain ⟨ρs,hρs,Cs,-,hleaf⟩ := leaf_fields.{u} κ
  have hl : 1 ≤ max κ.Cg Cs := κ.one_le_Cg.trans (le_max_left _ _)
  generalize hCl : max κ.Cg Cs = Cl at hl
  obtain ⟨ρt,hρt⟩ := recovery_threshold.{0,0,0} hl
  obtain ⟨c,hc,hat⟩ := exists_atoms.{u} κ hl
  let κ' := intervalConstants hl hc
  let e₀ : ℝ := min (1/64) (min ρs ρt)
  have he₀ : 0 < e₀ := lt_min (by norm_num) (lt_min hρs.1 hρt.1)
  -- the constants of all orders
  obtain ⟨Cm,hCm,hQ⟩ := exists_sequence (Q := fun m Cj C => ∃ c₀, 1 ≤ c₀ ∧
      (1 + 36 * Cl ^ 2) * c₀ + 2 ≤ C ∧ ∀ x : IntervalModel.{0,0,0} κ', x.LowerBound m Cj →
        x.η ≤ e₀ → ∀ (K : ClosedCut x.P.J) (hK : K.left < K.right),
          OrderEstimates x.P x.W x.η c₀ m K hK) (by
    intro m hm Cj hCj
    obtain ⟨c₀,hc₀,h⟩ := cut_closure κ' hρt hm Cj hCj e₀
    refine ⟨(1 + 36 * Cl ^ 2) * c₀ + 2,by nlinarith [sq_nonneg Cl],fun Cj' he => ⟨c₀,hc₀,le_rfl,
      fun x hx hη K hK => h rfl rfl rfl rfl rfl he x hx (le_min hη (hη.trans ?_)) K hK⟩⟩
    exact (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e₀,⟨he₀,(min_le_left _ _).trans (by norm_num)⟩,max (Cm 1) (2 * Cl + c 0),
    (hCm 1 le_rfl).trans (le_max_left _ _),Cm,hCm,fun {S} D hη => ?_⟩
  -- the low estimates and the interval datum
  have hη₀ : 0 < κ.M * D.ε := mul_pos (zero_lt_one.trans_le κ.one_le_M) D.pos
  have hlow : LowEstimates D.framed D.entries D.faces Cl (κ.M * D.ε) := hCl ▸ D.low_estimates
    (hleaf S D (hη.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hCl' : Cl ≤ max (Cm 1) (2 * Cl + c 0) := by
    refine le_trans ?_ (le_max_right _ _)
    linarith [hc 0]
  have hmax := hlow.mono hCl'
  refine ⟨hmax,fun m s => D.toReferenceProduct.geometricSize_lt_top hlow m s,
    EntryFamilies.nonempty D,fun R => ⟨?_,R.lowered⟩⟩
  have ha := hat R hlow
  -- induction on the order
  have key : ∀ m, 1 ≤ m → ∃ c₀, 1 ≤ c₀ ∧ (1 + 36 * Cl ^ 2) * c₀ + 2 ≤ Cm m ∧
      ∀ (K : ClosedCut D.framed.J) (hK : K.left < K.right),
        OrderEstimates D.framed R.data (κ.M * D.ε) c₀ m K hK := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      obtain ⟨c₀,hc₀,hle,h⟩ := hQ m hm
      refine ⟨c₀,hc₀,hle,h (R.model hl hc hlow ha) (fun j hj hjm K hK => ?_) hη⟩
      obtain ⟨c₁,hc₁,hle₁,h₁⟩ := ih j hjm hj
      exact (h₁ K hK).mono (by nlinarith [sq_nonneg Cl]) hη₀.le
  -- the first order on the whole interval
  obtain ⟨c₁,hc₁,hle₁,h₁⟩ := key 1 le_rfl
  have hN : D.framed.slab.sizeN (whole D.framed) D.entries 1 ≤
      ENNReal.ofReal c₁ * D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) 1 :=
    (h₁ (whole D.framed) D.framed.lt).fields_le
  have hC : c 0 + 2 * Cl ≤ max (Cm 1) (2 * Cl + c 0) := (add_comm _ _).trans_le (le_max_right _ _)
  refine ⟨fun j => (ha j).waves,fun j K hK a => ⟨((ha j).fields K hK a).1,
      ((ha j).fields K hK a).2.1⟩,fun j K hK => Finset.sum_congr rfl fun a _ =>
        congrArg ENNReal.ofReal ((ha j).fields K hK a).2.2,fun K hK => ?_,low_sources hmax,
    time_time D.jet.euclidean D.entries,low_scalar hmax,fun K => ?_,fun m hm K hK => ?_,
    fun m hm K hK => ?_,fun m hm => iSup_le fun s => ?_,iSup_le fun s => ?_,?_⟩
  · refine le_trans (le_of_eq ?_) ((low_zero hlow K (zero_le_one.trans (hc 0))
      ((ha 0).base rfl K hK)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((add_comm _ _).trans_le hC) hη₀.le)))
    simp only [add_assoc]
    rfl
  · exact (bulk_gradient D.framed D.entries K).trans_le
      ((le_add_self.trans le_self_add).trans (low_sources hmax K))
  · obtain ⟨c₀,hc₀,hle,h⟩ := key m hm
    exact (h K hK).mono (by nlinarith [sq_nonneg Cl]) hη₀.le
  · obtain ⟨c₀,hc₀,hle,h⟩ := key m hm
    exact (h K hK).mixed_le (zero_le_one.trans hc₀) hη₀.le (by nlinarith [sq_nonneg Cl])
  · obtain ⟨c₀,hc₀,hle,h⟩ := key m hm
    exact le_add_self.trans (((h (whole D.framed) D.framed.lt).mono
      (by nlinarith [sq_nonneg Cl]) hη₀.le).leaf_le ⟨s.val,s.property⟩)
  · have k₁ : D.framed.slab.leaves.slice 2 (curvatureField D.jet.euclidean) s ≤
        D.framed.slab.sizeN (whole D.framed) D.entries 1 := by
      refine le_trans ?_ (D.framed.slab.slice_le_sizeN (K := whole D.framed) (B := D.entries)
        zero_le_one ⟨s.val,s.property⟩)
      refine le_trans (le_of_eq ?_)
        (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
      simp only [Leaves.slice,jet_zero]
      rfl
    have k₂ := second_top hlow (D.toReferenceProduct.sizeN_lt_top 1) s
    calc _ ≤ D.framed.slab.sizeN (whole D.framed) D.entries 1 +
          ENNReal.ofReal (36 * Cl ^ 2) * D.framed.slab.sizeN (whole D.framed) D.entries 1 :=
          add_le_add k₁ k₂
      _ = ENNReal.ofReal (1 + 36 * Cl ^ 2) *
          D.framed.slab.sizeN (whole D.framed) D.entries 1 := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,add_mul,one_mul]
      _ ≤ ENNReal.ofReal (1 + 36 * Cl ^ 2) * (ENNReal.ofReal c₁ *
          D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) 1) := mul_le_mul_right hN _
      _ = ENNReal.ofReal ((1 + 36 * Cl ^ 2) * c₁) *
          D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) 1 := by
          rw [ENNReal.ofReal_mul (by positivity),mul_assoc]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · exact ((h₁ (whole D.framed) D.framed.lt).mono (c' := max (Cm 1) (2 * Cl + c 0))
      (le_max_of_le_left (by nlinarith [sq_nonneg Cl])) hη₀.le).budget_le

end Curvature.Recovery.Budgets
