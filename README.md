# TCG Tools

* **Store search**: price and stock of a card list across online stores, compared with the Liga minimum
* **Want list image**: paste the cards you are looking for and get one picture of them, with how many of each, to send on WhatsApp instead of a list in text
* **Metagame**: MTGO Challenge win rates (non-mirror) for every format, from the Videre Project API

## Website

Want list image and Metagame are also a website on GitHub Pages: https://vinithedev.github.io/tcg-tools/

The workflow `.github/workflows/metagame.yml` builds and publishes it every day at 09:17 UTC with the new Challenges, and after every push to `main` that changes the program or `data/`. Store search only works in the program (it has to open the stores' pages itself), so the website explains how to run it.

To build the website locally (it downloads what is new first):

```
python tcg_tools.py --build-site _site
```

`--no-update` builds it from the data already saved. To see it, run `python -m http.server -d _site 8000` and open http://localhost:8000.

## Install

Python 3.12 or newer.

```
pip install -r requirements.txt
```

## Run

```
python tcg_tools.py
```
