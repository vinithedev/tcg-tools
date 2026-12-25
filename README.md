# TCG Tools

## Website

https://vinithedev.github.io/tcg-tools/

* **Metagame**: MTGO Challenge win rates (non-mirror) for every format, from the [Videre Project API](https://videreproject.com), updated every day
* **Want list image**: paste the cards you are looking for and get one picture of them, to send in messaging apps instead of a list in text

## Store search (Brazil)

O Store search é um programa à parte, que **só funciona no seu computador** (não está no site). Ele existe para **evitar pagar frete**.

A ideia é pesquisar as lojas perto de você, onde dá para retirar as cartas sem frete, e decidir se vale mais a pena:

* comprar na loja próxima, um pouco mais caro, mas **sem pagar frete**; ou
* comprar na **LigaMagic**, mais barato, mas **pagando frete**.

### O que ele faz

* Você informa as lojas (uma por linha) e a lista de cartas (uma por linha; o nome pode ser completo ou parcial).
* O botão **Save lists** guarda as duas listas para a próxima vez, no arquivo `saved-lists.json`, na pasta `store-search`. Você também pode editar esse arquivo à mão. Para voltar às listas padrão, apague o arquivo.
* Ele procura cada carta em cada loja e mostra:
  * o **menor preço de cada carta**, com a loja, a condição e a quantidade em estoque;
  * **todas as ofertas em estoque**, com edição, idioma, condição e extras (foil etc.), com filtro e ordenação por coluna.
* Para cada carta há um link para abrir a busca na Liga (Magic, One Piece, Riftbound ou Pokémon, à sua escolha) e um campo para você digitar o **preço mínimo da Liga**. O programa mostra a **diferença entre a loja e a Liga**, para você comparar com o valor do frete. O mínimo digitado fica salvo no navegador.
* Funciona com lojas que usam a mesma plataforma de e-commerce de cartas (páginas `?view=ecom/itens` e `?view=ecom/item`). Ele respeita o `robots.txt` de cada loja e espera entre um pedido e outro, para não sobrecarregar as lojas.

Ele não pode ficar no site porque precisa abrir as páginas das lojas, e um site comum não tem permissão para isso (CORS). Por isso roda no seu computador.

### Como usar

1. Instale o [Python](https://www.python.org/downloads/) 3.12 ou mais novo. No Windows, marque "Add python.exe to PATH" no instalador.
2. Baixe o projeto: [tcg-tools (ZIP)](https://github.com/vinithedev/tcg-tools/archive/refs/heads/main.zip) e extraia.
3. Abra um terminal na pasta `store-search` do projeto extraído e rode:

   ```
   pip install -r requirements.txt
   python store_search.py
   ```

4. A página abre no navegador, em http://localhost:8765. Para sair, feche a janela do terminal.

Os arquivos ficam na pasta [`store-search/`](store-search/) deste repositório.
