import Curvature.Geometry.EmbeddedClock
import Curvature.ProductSlab.Pullback
import Curvature.Terminal.Collar.Window

/-!
# The product near one window

For `st:fd198-1:attach-collar`. Let the field `G` on `K × N` be the pullback of the metric of a
normal product by the window map on a relatively open window of times. The product over the
window maps into both spacetimes by smooth maps with invertible differentials which preserve the
metrics and the differentials of the clocks. Hence `G` is a smooth Lorentzian metric near the
window, and the clock square, the lapse, the normal, the Ricci tensor and both induced forms of
the fibres are those of the given spacetime.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Harmonic (X)
open NormalLapse (leaf)
open ProductSlab (Etale)
open ShiftedMetric (dv dv_invertible dv_timeVector model timeVector val_smooth)
open Time (halfModel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

/-- The pointwise conditions of a smooth metric of signature `(-,+,+,+)`. -/
structure LorentzAt {K : Time.Domain} {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    (G : BilinearField model (K × N)) (z : K × N) : Prop where
  symm : ∀ u v, G z u v = G z v u
  nondegenerate : Function.Injective (G z)
  entries : ∀ a, z ∈ (extChartAt model a).source →
    HasSmoothEntriesAt model (finBasis ℝ (ℝ × X)) G a z
  frame : ∃ b : Basis (Fin (finrank ℝ (ℝ × X))) ℝ (TangentSpace model z),
    ∃ h : 0 < finrank ℝ (ℝ × X), Observer.LorentzFrame (G z).toBilinForm b ⟨0,h⟩

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    {J K : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}

theorem model_finrank : finrank ℝ (ℝ × X) = 4 := by
  rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lorentzian_of_points {G : BilinearField model (K × N)} (h : ∀ z, LorentzAt G z) :
    IsLorentzian model G := by
  refine ⟨⟨fun z => (h z).symm,fun z => (h z).nondegenerate,fun z => (h z).entries⟩,?_,fun z => ?_⟩
  · rw [model_finrank]
    norm_num
  · obtain ⟨b,_,hb⟩ := (h z).frame
    exact ⟨b,hb⟩

/-- A field on `K × N` which is the pullback of the metric of a normal product on a relatively
open window `A` of times by the map `(v,p) ↦ F(v-σ,p)`. -/
structure Window (G : BilinearField model (K × N)) (I : ModelWithCorners ℝ E H)
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ) (F : ℝ × N → M) (A : Time.Domain)
    (σ : ℝ) : Prop where
  product : NormalLapse.Product (V := X) I g J t F
  sub : A.carrier ⊆ K.carrier
  shift : ∀ v ∈ A.carrier, v-σ ∈ J.carrier
  isOpen : IsOpen {v : K | v.val ∈ A.carrier}
  agrees : ∀ z : K × N, z.1.val ∈ A.carrier → G z = inducedField model I (win K F σ) g z

namespace Window

variable {G : BilinearField model (K × N)} {A : Time.Domain} {σ : ℝ}
    (W : Window G I g J t F A σ)
include W

theorem mem_nhds {z : K × N} (hz : z.1.val ∈ A.carrier) :
    ∀ᶠ w : K × N in 𝓝 z, w.1.val ∈ A.carrier :=
  continuous_fst.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hz)

theorem near {z : K × N} (hz : z.1.val ∈ A.carrier) :
    ∀ᶠ w : K × N in 𝓝 z, w.1.val-σ ∈ J.carrier :=
  (W.mem_nhds hz).mono fun _ h => W.shift _ h

theorem all (z : A × N) : ∀ᶠ w : A × N in 𝓝 z, w.1.val-σ ∈ J.carrier :=
  Eventually.of_forall fun w => W.shift _ w.1.property

variable [IsManifold S₃ ∞ N]

theorem inc_etale : Etale model model (inc N W.sub : A × N → K × N) where
  dim := rfl
  smooth := inc_smooth W.sub
  extensions := inc_extensions W.sub
  invertible := inc_invertible W.sub

/-- Both maps induce the same metric over the window. -/
theorem induced :
    inducedField model model (inc N W.sub) G = inducedField model I (win A F σ) g := by
  funext z
  have hz : (inc N W.sub z).1.val ∈ A.carrier := z.1.property
  have hd := mfderiv_comp z ((win_smooth W.product (W.near hz)).mdifferentiableAt (by simp))
    ((inc_smooth W.sub).mdifferentiable (by simp) z)
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [inducedField_apply,W.agrees _ hz,inducedField_apply,inducedField_apply]
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  exact (congrArg₂ (fun a b => g (win K F σ (inc N W.sub z)) a b) hu hv).symm

theorem win_clock (z : A × N) (v : TangentSpace model z) :
    mvfderiv model (t ∘ win A F σ) z v = mvfderiv model (clock A N) z v := by
  have he : t ∘ win A F σ = fun z : A × N => clock A N z - σ :=
    funext fun z => W.product.level _ (W.shift _ z.1.property) _
  have hd := (clock_smooth (K := A) (N := N)).mdifferentiable z
  have h := (hd.hasMFDerivAt.sub (hasMFDerivAt_const σ z)).congr_mfderiv (sub_zero _)
  rw [he]
  exact DFunLike.congr_fun h.mfderiv v

variable [IsManifold I ∞ M]

theorem frame {z : K × N} (hz : z.1.val ∈ A.carrier) :
    ∃ b : Basis (Fin (finrank ℝ (ℝ × X))) ℝ (TangentSpace model z),
      ∃ h : 0 < finrank ℝ (ℝ × X), Observer.LorentzFrame (G z).toBilinForm b ⟨0,h⟩ := by
  obtain ⟨L,hL⟩ := win_invertible W.product (W.near hz)
  obtain ⟨b,hb⟩ := W.product.metric.frame (win K F σ z)
  have hd : finrank ℝ E = finrank ℝ (ℝ × X) := W.product.dimension.trans model_finrank.symm
  refine ⟨(b.map L.symm.toLinearEquiv).reindex (finCongr hd),by rw [model_finrank]; norm_num,
    fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,W.agrees z hz,inducedField_apply,← hL,
    Module.Basis.reindex_apply,Module.Basis.reindex_apply,Module.Basis.map_apply,
    Module.Basis.map_apply]
  change g _ (L (L.symm (b _))) (L (L.symm (b _))) = _
  rw [L.apply_symm_apply,L.apply_symm_apply]
  refine (hb _ _).trans ?_
  simp only [finCongr_symm,finCongr_apply,Fin.ext_iff,Fin.val_cast]

/-- The field is a smooth Lorentzian metric near the window. -/
theorem lorentzAt {z : K × N} (hz : z.1.val ∈ A.carrier) : LorentzAt G z where
  symm u v := by
    rw [W.agrees z hz]
    exact W.product.metric.symm _ _ _
  nondegenerate := by
    intro u v h
    rw [W.agrees z hz] at h
    have hi := win_invertible W.product (W.near hz)
    apply hi.injective
    apply W.product.metric.nondegenerate
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w',rfl⟩ := hi.surjective w
    exact DFunLike.congr_fun h w'
  entries a ha := by
    obtain ⟨f,U,hf⟩ := win_representative W.product (W.near hz) ha
      (mem_extChartAt_source (I := I) (win K F σ z))
    exact entries_of_local W.product.metric.toSmoothMetric ha hf (W.mem_nhds hz)
      (fun w hw => (win_smooth W.product (W.near hw)).mdifferentiableAt (by simp))
      fun w hw => W.agrees w hw
  frame := W.frame hz

/-- The window map over the window. -/
theorem win_etale : Etale model I (win A F σ) where
  dim := model_finrank.trans W.product.dimension.symm
  smooth z := win_smooth W.product (W.all z)
  extensions z _ _ ha hb := win_representative W.product (W.all z) ha hb
  invertible z := win_invertible W.product (W.all z)

variable (hG : IsLorentzian model G)

/-- The metric over the window. -/
abbrev local_metric : SmoothMetric model (inducedField model model (inc N W.sub) G) :=
  W.inc_etale.metric hG.toSmoothMetric

omit [IsManifold I ∞ M] in
theorem win_iso (z : A × N) (u v : TangentSpace model z) :
    inducedField model model (inc N W.sub) G z u v =
      g (win A F σ z) (mfderiv model I (win A F σ) z u) (mfderiv model I (win A F σ) z v) := by
  rw [W.induced]
  rfl

include hG

theorem clockSquare_eq (z : A × N) :
    clockSquare model G (clock K N) (inc N W.sub z) = clockSquare I g t (win A F σ z) := by
  have h₁ := (W.local_metric hG).clockSquare_map hG.toSmoothMetric W.inc_etale.mdiff
    W.inc_etale.extensions rfl (fun _ _ _ => rfl) clock_smooth (fun _ => rfl) z
  have h₂ := (W.local_metric hG).clockSquare_map W.product.metric.toSmoothMetric W.win_etale.mdiff
    W.win_etale.extensions W.win_etale.dim W.win_iso W.product.clock
    (fun z => ContinuousLinearMap.ext (W.win_clock z)) z
  exact h₁.symm.trans h₂

theorem lapse_eq (z : A × N) :
    lapse model G (clock K N) (inc N W.sub z) = lapse I g t (win A F σ z) := by
  have h₁ := (W.local_metric hG).lapse_map hG.toSmoothMetric W.inc_etale.mdiff
    W.inc_etale.extensions rfl (fun _ _ _ => rfl) clock_smooth (fun _ => rfl) z
  have h₂ := (W.local_metric hG).lapse_map W.product.metric.toSmoothMetric W.win_etale.mdiff
    W.win_etale.extensions W.win_etale.dim W.win_iso W.product.clock
    (fun z => ContinuousLinearMap.ext (W.win_clock z)) z
  exact h₁.symm.trans h₂

/-- Vacuum passes to the product over the window. -/
theorem ricci_eq (hv : W.product.metric.toSmoothMetric.Vacuum) (z : A × N) :
    hG.toSmoothMetric.ricciJet 0 (inc N W.sub z) = 0 := by
  have hz : (W.local_metric hG).ricciJet 0 z = 0 := by
    ext v
    refine ((W.local_metric hG).ricciJet_map W.product.metric.toSmoothMetric W.win_etale.mdiff
      W.win_etale.extensions W.win_etale.dim W.win_iso 0 z v).trans ?_
    rw [hv]
    rfl
  ext v
  have h₁ := (W.local_metric hG).ricciJet_map hG.toSmoothMetric W.inc_etale.mdiff
    W.inc_etale.extensions rfl (fun _ _ _ => rfl) 0 z
    (fun i => (W.inc_etale.push z).symm (v i))
  rw [hz] at h₁
  refine Eq.trans ?_ h₁.symm
  congr 1
  funext i
  exact (W.inc_etale.push_symm z (v i)).symm

theorem normal_eq (z : A × N) :
    mfderiv model I (win K F σ) (inc N W.sub z) (normal model G (clock K N) (inc N W.sub z)) =
      normal I g t (win A F σ z) := by
  have h₁ := (W.local_metric hG).normal_map hG.toSmoothMetric W.inc_etale.mdiff
    W.inc_etale.extensions rfl (fun _ _ _ => rfl) clock_smooth (fun _ => rfl) z
  have h₂ := (W.local_metric hG).normal_map W.product.metric.toSmoothMetric W.win_etale.mdiff
    W.win_etale.extensions W.win_etale.dim W.win_iso W.product.clock
    (fun z => ContinuousLinearMap.ext (W.win_clock z)) z
  have hz : (inc N W.sub z).1.val ∈ A.carrier := z.1.property
  have hd := mfderiv_comp z ((win_smooth W.product (W.near hz)).mdifferentiableAt (by simp))
    ((inc_smooth W.sub).mdifferentiable (by simp) z)
  rw [← h₁]
  exact (DFunLike.congr_fun hd _).symm.trans h₂

/-- The normal velocity of real time is the unit time tangent. -/
theorem velocity_eq (z : A × N) :
    normalVelocity model G (clock K N) (inc N W.sub z) =
      (timeVector (A.inclusion W.sub z.1),(0 : TangentSpace S₃ z.2)) := by
  have hz : (inc N W.sub z).1.val ∈ A.carrier := z.1.property
  have h : mfderiv model I (win K F σ) (inc N W.sub z)
      (timeVector (A.inclusion W.sub z.1),(0 : TangentSpace S₃ z.2)) =
        normalVelocity I g t (win A F σ z) := by
    refine (win_deriv W.product (W.near hz) _ _).trans ?_
    have h₁ : dv (inc N W.sub z).1 (timeVector (A.inclusion W.sub z.1)) = 1 := dv_timeVector _
    rw [h₁,one_smul]
    exact (congrArg (fun w => normalVelocity I g t (win A F σ z) + w)
      (map_zero (mfderiv S₃ I (leaf F (z.1.val-σ)) z.2))).trans (add_zero _)
  apply (win_invertible W.product (W.near hz)).injective
  refine Eq.trans ?_ h.symm
  rw [normalVelocity,map_smul,W.lapse_eq hG]
  exact congrArg (lapse I g t (win A F σ z) • ·) (W.normal_eq hG z)

theorem timelike (z : A × N) : clockSquare model G (clock K N) (inc N W.sub z) < 0 := by
  rw [W.clockSquare_eq hG]
  exact W.product.timelike _

/-- The fibres carry the forms of the leaves in the labels. -/
theorem level_forms (ht : ∀ z, clockSquare model G (clock K N) z < 0) (s : A) (x : N)
    (u v : TangentSpace S₃ x) :
    inducedField S₃ model (slice (A.inclusion W.sub s)) G x u v =
      inducedField S₃ I (leaf F (s.val-σ)) g x u v ∧
    Hypersurface.secondForm S₃ model hG.toSmoothMetric (slice (A.inclusion W.sub s))
        (fun y => normal model G (clock K N) (slice (A.inclusion W.sub s) y)) x u v =
      Hypersurface.secondForm S₃ I W.product.metric.toSmoothMetric (leaf F (s.val-σ))
        (fun y => normal I g t (leaf F (s.val-σ) y)) x u v := by
  have hj := ((slice_smooth s).mdifferentiable (by simp) x : MDifferentiableAt S₃ model
    (slice s : N → A × N) x)
  have hT (z : A × N) : clockSquare model (inducedField model model (inc N W.sub) G)
      (clock A N) z < 0 :=
    ((W.local_metric hG).clockSquare_map hG.toSmoothMetric W.inc_etale.mdiff
      W.inc_etale.extensions rfl (fun _ _ _ => rfl) clock_smooth (fun _ => rfl) z).trans_lt (ht _)
  have h₁ := (W.local_metric hG).embedded_level_transport hG.toSmoothMetric W.inc_etale.mdiff
    W.inc_etale.extensions rfl (fun _ _ _ => rfl) clock_smooth clock_smooth (fun _ => rfl) hT ht
    hj (mdifferentiableAt_id (x := x)) ((slice_smooth (A.inclusion W.sub s)).mdifferentiable
      (by simp) x) (j' := slice (A.inclusion W.sub s)) rfl u v
  have h₂ := (W.local_metric hG).embedded_level_transport W.product.metric.toSmoothMetric
    W.win_etale.mdiff W.win_etale.extensions W.win_etale.dim W.win_iso clock_smooth W.product.clock
    (fun z => ContinuousLinearMap.ext (W.win_clock z)) hT W.product.timelike hj
    (mdifferentiableAt_id (x := x)) ((W.product.leaf_smooth (W.shift _ s.property)).mdifferentiable
      (by simp) x) (j' := leaf F (s.val-σ)) rfl u v
  rw [mfderiv_id] at h₁ h₂
  exact ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩

end Window

end Curvature.Terminal.Collar
